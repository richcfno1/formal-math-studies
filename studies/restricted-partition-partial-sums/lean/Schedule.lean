import Boundary

open Finset
namespace PartialSums

def Schedule (d n : ℕ) (Q : Finset ℕ) :=
  (2 ≤ n → n ∈ Q) ∧
  ∀ j, 2 ≤ j → j ≤ n → ∃ i ∈ insert 1 Q, i < j ∧ j ≤ i + d

def Seen (b p n : ℕ) (Q : Finset ℕ) (K : ℕ → ℕ) :=
  ∀ j ∈ Q, j ≤ n → Allowed b p ((range j).sum K)

def Detects (b p n : ℕ) (Q : Finset ℕ) :=
  ∀ K, Rows b p (range n) K → (Survives b p (range n) K ↔ Seen b p n Q K)

variable {b p n d : ℕ} {K : ℕ → ℕ} {Q : Finset ℕ}

theorem singletonClear (hr : Rows b p (range n) K) (h : 1 ≤ n) :
    Clear b p (range 1) K := by
  intro j
  simpa using hr 0 (mem_range.mpr h) j

theorem extendStep (hp : 2 ≤ p) (hb : p ≤ b) (hd : (d+1)*(p-1) < b)
    (hr : Rows b p (range n) K) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) (hg : j ≤ i+d)
    (hc : Clear b p (range i) K) (ht : Allowed b p ((range j).sum K)) :
    Clear b p (range j) K := by
  have hu : Clear b b (range j) K := by
    intro a
    let f k := digit b (K k) a
    have h := sum_range_add_sum_Ico f hij
    change (range i).sum f + (Ico i j).sum f = (range j).sum f at h
    have hl : (range i).sum f < p := hc a
    have he : (Ico i j).sum f ≤ ∑ _k ∈ Ico i j, (p-1) := by
      apply sum_le_sum
      intro k hk
      exact Nat.le_sub_one_of_lt (hr k (mem_range.mpr ((mem_Ico.mp hk).2.trans_le hj)) a)
    rw [sum_const,Nat.card_Ico,smul_eq_mul] at he
    have hu := Nat.mul_le_mul_right (p-1) (show j-i ≤ d by omega)
    rw [add_mul,one_mul] at hd
    change (range j).sum f < b
    omega
  intro a
  exact (columnEq (hp.trans hb) le_rfl hu a).symm.trans_lt (ht a)

theorem sufficesSchedule (hp : p.Prime) (hb : p ≤ b) (hd : (d+1)*(p-1) < b)
    (hs : Schedule d n Q) : Detects b p n Q := by
  intro K hr
  have hm := hp.two_le
  rw [criterion (hm.trans hb) hp hr]
  refine ⟨fun h j _ hj => h.passes hm hb _ (range_mono hj),fun ht => ?_⟩
  have aux : ∀ j ≤ n, (2 ≤ j → j ∈ Q) → Clear b p (range j) K := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hq
      by_cases h : 2 ≤ j
      · obtain ⟨i,hi,hij,hg⟩ := hs.2 j h hj
        have hc := ih i hij (by omega) (by intro h1; exact (mem_insert.mp hi).resolve_left (by omega))
        exact extendStep hm hb hd hr hij.le hj hg hc (ht j (hq h) hj)
      · rcases (show j = 0 ∨ j = 1 by omega) with he | he <;> subst j
        · intro l
          simp [hp.pos]
        · exact singletonClear hr hj
  exact aux n le_rfl hs.1

end PartialSums
