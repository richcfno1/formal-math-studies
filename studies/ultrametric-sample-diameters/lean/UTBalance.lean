import UTFiber
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Which reorderings of the merge multiset maximize ambiguity? -/

namespace TreeD
open Finset

def make (p : Merge) (z : ℕ) := if z = p.1+p.2 then 1 else 0
def spend (p : Merge) (z : ℕ) :=
  (if z = p.1 then takeA p else 0) + (if z = p.2 then takeB p else 0)
def births (T : Schedule) : Stock := fun z => (T.map (fun p => make p z)).sum
def demand (T : Schedule) : Stock := fun z => (T.map (fun p => spend p z)).sum

def Balance (s : Stock) (T : Schedule) (u : Stock) :=
  ∀ z, s z + births T z = demand T z + u z

/-- No child size used now is produced at a later rank. -/
def Early (T : Schedule) := T.Pairwise fun p q => q.1+q.2 ≠ p.1 ∧ q.1+q.2 ≠ p.2

variable {s u : Stock} {p : Merge} {T U : Schedule} {n z : ℕ}

theorem step_balance (h : Ready s p) (z : ℕ) :
    step s p z + spend p z = s z + make p z := by
  obtain ⟨⟨ha,hb⟩,hl,hr⟩ := h
  have ht : p.1 = p.2 → takeB p = 0 := by intro e; simp [takeB,e]
  unfold step spend make
  have hl' : z = p.1 → takeA p ≤ s z := fun h => h.symm ▸ hl
  have hr' : z = p.2 → takeB p ≤ s z := fun h => h.symm ▸ hr
  split_ifs <;> omega

theorem balance_cons (h : Ready s p) :
    Balance s (p::T) u ↔ Balance (step s p) T u := by
  unfold Balance
  apply forall_congr'
  intro z
  have hb := step_balance h z
  simp only [births,demand,List.map_cons,List.sum_cons]
  omega

theorem balance (h : legal s T) : Balance s T (endStock s T) := by
  induction T generalizing s with
  | nil => simp [Balance,endStock,births,demand]
  | cons p T ih =>
    rw [legal] at h
    exact (balance_cons h.1).mpr (ih h.2)

theorem perm_balance (h : T.Perm U) (b : Balance s T u) : Balance s U u := by
  intro z
  unfold births demand
  rw [← (h.map (fun p => make p z)).sum_eq,← (h.map (fun p => spend p z)).sum_eq]
  exact b z

theorem born_zero : births T z = 0 ↔ ∀ p ∈ T, p.1 + p.2 ≠ z := by
  induction T with
  | nil => simp [births]
  | cons p T ih =>
    change make p z + births T z = 0 ↔ _
    rw [Nat.add_eq_zero_iff,ih,List.forall_mem_cons]
    simp [make,eq_comm]

theorem early_head : Early (p::T) ↔ (births T p.1 = 0 ∧ births T p.2 = 0) ∧ Early T := by
  simp only [Early,List.pairwise_cons,born_zero,forall_and]

theorem early_legal (hb : Balance s T u) (he : Early T) (ho : ∀ p ∈ T, Ordered p) :
    legal s T ∧ endStock s T = u := by
  induction T generalizing s with
  | nil =>
    refine ⟨trivial,funext fun z => ?_⟩
    simpa [births,demand,endStock] using hb z
  | cons p T ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp ho
    obtain ⟨⟨hl,hr⟩,he'⟩ := early_head.mp he
    have h1 (z : ℕ) (hz : births T z = 0) (h : z < p.1+p.2) : spend p z ≤ s z := by
      have hh : s z + (make p z + births T z) = spend p z + demand T z + u z := hb z
      rw [hz,make,ite_eq_right h.ne] at hh
      omega
    have ha := hp.1
    have hd := hp.2
    have hl' := h1 _ hl (by omega)
    have hr' := h1 _ hr (by omega)
    simp only [spend,ite_true] at hl' hr'
    have h : Ready s p := ⟨hp,by omega,by omega⟩
    obtain ⟨a,b⟩ := ih ((balance_cons h).mp hb) he' ht
    exact ⟨⟨h,a⟩,b⟩

def reorder (T : Schedule) :=
  T.mergeSort (fun p q => decide (p.1+p.2 ≤ q.1+q.2))

theorem reorder_perm (T : Schedule) : (reorder T).Perm T := List.mergeSort_perm _ _

theorem reorder_early (h : ∀ p ∈ T, Ordered p) : Early (reorder T) := by
  have hs : List.Pairwise (fun p q => decide (p.1+p.2 ≤ q.1+q.2) = true) (reorder T) :=
    List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  apply hs.imp_of_mem
  intro p q hp _ e
  obtain ⟨ha,hb⟩ := h p ((reorder_perm T).mem_iff.mp hp)
  simp only [decide_eq_true_eq] at e
  omega

theorem reorder_complete (h : Complete n T) : Complete n (reorder T) := by
  obtain ⟨hl,hg,hf,hs⟩ := h
  have ho := ordered_all hg
  have hp := reorder_perm T
  obtain ⟨ha,hb⟩ := early_legal (perm_balance hp.symm (balance hg)) (reorder_early ho)
    (fun p e => ho p (hp.mem_iff.mp e))
  exact ⟨by rw [hp.length_eq,hl],ha,hb.trans hf,fun p e => hs p (hp.mem_iff.mp e)⟩

end TreeD
