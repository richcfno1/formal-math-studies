import Maximum

namespace FixedParts

open Finset

def Unimodal (u : ℕ → ℕ) : Prop :=
  ∃ r : ℕ, MonotoneOn u (Set.Iic r) ∧ AntitoneOn u (Set.Ici r)

def StrongLC (u : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → u i * u (j+1) ≤ u (i+1) * u j

theorem peak {u : ℕ → ℕ} (lc : StrongLC u) {r : ℕ} (hr : ∀ i, u i ≤ u r) :
    MonotoneOn u (Set.Iic r) ∧ AntitoneOn u (Set.Ici r) := by
  by_cases hz : u r = 0
  · have zz (i : ℕ) : u i = 0 := by have := hr i; omega
    constructor <;> intro a _ b _ _ <;> rw [zz a,zz b]
  constructor
  · intro a _ b hb hab
    change b ≤ r at hb
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      apply (ih (by omega)).trans
      have h := lc b (r-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact Nat.le_of_mul_le_mul_right (h.trans <| Nat.mul_le_mul_left _ (hr _)) (by omega)
  intro a ha b hb hab
  clear hb
  change r ≤ a at ha
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h := lc r b (by omega)
    exact (Nat.le_of_mul_le_mul_left (h.trans <| Nat.mul_le_mul_right _ (hr _))
      (by omega)).trans ih

theorem unimodal_of_strong {u : ℕ → ℕ} (lc : StrongLC u) (k : ℕ)
    (hk : ∀ q, k ≤ q → u q = 0) : Unimodal u := by
  obtain ⟨r,_,hr⟩ := exists_max_image (range (k+1)) u ⟨0, by simp⟩
  refine ⟨r, peak lc fun i => ?_⟩
  by_cases hi : i < k+1
  · exact hr i (mem_range.mpr hi)
  rw [hk i (by omega)]
  exact Nat.zero_le _

theorem unimodal (n k : ℕ) : Unimodal (exactAt n k) :=
  unimodal_of_strong (fun _ _ h => strong n k h) k (fun _ h => beyond h)

/-- Weight the last position attaining the maximum. -/
def weighted (w : ℕ → ℕ) (n k q : ℕ) : ℕ :=
  ∑ i ∈ range n, w i * term n k q i

theorem weighted_strong (w : ℕ → ℕ) (n k : ℕ) : StrongLC (weighted w n k) := by
  intro q r hqr
  rcases hqr.eq_or_lt with he|ht
  · rw [he,Nat.mul_comm]
  unfold weighted
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_mul_mul_comm,mul_mul_mul_comm (w i) _ (w j)]
  exact Nat.mul_le_mul_left _ (term_compare k (mem_range.mp hi) (mem_range.mp hj) ht)

theorem weighted_unimodal (w : ℕ → ℕ) (n k : ℕ) : Unimodal (weighted w n k) := by
  apply unimodal_of_strong (weighted_strong w n k) k
  intro q h
  unfold weighted
  apply sum_eq_zero
  intro i _
  rw [term,counts_neg (by omega),Nat.mul_zero]

end FixedParts
