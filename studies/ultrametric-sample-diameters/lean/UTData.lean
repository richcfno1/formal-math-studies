import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diameter jumps of ordered samples with replacement -/

namespace TreeD
open Finset

abbrev Merge := ℕ × ℕ
abbrev Schedule := List Merge

def Ordered (p : Merge) := 0 < p.1 ∧ p.1 ≤ p.2

def leftOnly (p : Merge) (k : ℕ) :=
  univ.image (fun f : Fin k → Fin p.1 => fun i => (Sum.inl (f i) : Fin p.1 ⊕ Fin p.2))

def rightOnly (p : Merge) (k : ℕ) :=
  univ.image (fun f : Fin k → Fin p.2 => fun i => (Sum.inr (f i) : Fin p.1 ⊕ Fin p.2))

/-- Tuples whose least containing vertex is the current merge. -/
def crossing (p : Merge) (k : ℕ) :=
  (univ : Finset (Fin k → Fin p.1 ⊕ Fin p.2)) \ (leftOnly p k ∪ rightOnly p k)

def jumps (T : Schedule) (k : ℕ) := T.map fun p => (crossing p k).card

theorem separation (p : Merge) {k : ℕ} (hk : 0 < k) :
    Disjoint (leftOnly p k) (rightOnly p k) := by
  rw [Finset.disjoint_left]
  intro f hf hg
  obtain ⟨u,_,rfl⟩ := mem_image.mp hf
  obtain ⟨v,_,h⟩ := mem_image.mp hg
  exact Sum.inr_ne_inl (congrFun h ⟨0,hk⟩)

theorem crossing_count (p : Merge) {k : ℕ} (hk : 0 < k) :
    (crossing p k).card + (p.1^k + p.2^k) = (p.1 + p.2)^k := by
  have hl : (leftOnly p k).card = p.1 ^ k := by
    unfold leftOnly
    rw [card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i)
  have hr : (rightOnly p k).card = p.2 ^ k := by
    unfold rightOnly
    rw [card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact fun _ _ h => funext fun i => Sum.inr.inj (congrFun h i)
  rw [← hl,← hr,← card_union_of_disjoint (separation p hk), crossing,
    card_sdiff_add_card_eq_card (subset_univ _), card_univ,Fintype.card_fun,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

theorem pair_count (p : Merge) : (crossing p 2).card = 2 * (p.1*p.2) := by
  apply Nat.add_right_cancel (m := p.1^2+p.2^2)
  rw [crossing_count p (by decide)]
  ring

theorem triple_count (p : Merge) :
    (crossing p 3).card = 3 * (p.1*p.2) * (p.1+p.2) := by
  apply Nat.add_right_cancel (m := p.1^3+p.2^3)
  rw [crossing_count p (by decide)]
  ring

theorem recover_pair {p q : Merge} (hp : Ordered p) (hq : Ordered q)
    (h2 : (crossing p 2).card = (crossing q 2).card)
    (h3 : (crossing p 3).card = (crossing q 3).card) : p = q := by
  rw [pair_count,pair_count] at h2
  have hm := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  rw [triple_count,triple_count,← hm] at h3
  have hs := Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (by decide : 0 < 3) (Nat.mul_pos hp.1 (hp.1.trans_le hp.2))) h3
  have ha := hp.2
  have hb := hq.2
  have h : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · have hl : p.1*q.2+q.1*p.1 < q.1*q.2+p.1*p.1 := by
        nlinarith [Nat.mul_lt_mul_of_lt_of_lt h (h.trans_le hb)]
      nlinarith [congrArg (fun z => z*p.1) hs]
    · exact h
    · have hl : q.1*p.2+p.1*q.1 < p.1*p.2+q.1*q.1 := by
        nlinarith [Nat.mul_lt_mul_of_lt_of_lt h (h.trans_le ha)]
      nlinarith [congrArg (fun z => z*q.1) hs]
  exact Prod.ext h (by omega)

theorem recover_schedule {T U : Schedule}
    (ht : ∀ p ∈ T, Ordered p) (hu : ∀ p ∈ U, Ordered p)
    (h2 : jumps T 2 = jumps U 2) (h3 : jumps T 3 = jumps U 3) : T = U := by
  induction T generalizing U with
  | nil => cases U <;> simp_all [jumps]
  | cons p T ih =>
    cases U with
    | nil => simp [jumps] at h2
    | cons q U =>
      simp only [jumps,List.map_cons,List.cons.injEq] at h2 h3
      rw [recover_pair (ht _ List.mem_cons_self) (hu _ List.mem_cons_self) h2.1 h3.1,
        ih (fun v h => ht v (List.mem_cons_of_mem _ h)) (fun v h => hu v
          (List.mem_cons_of_mem _ h)) h2.2 h3.2]

end TreeD
