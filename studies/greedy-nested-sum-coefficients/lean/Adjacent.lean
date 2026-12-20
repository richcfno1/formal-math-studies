import Exchange

open Finset
namespace Fried

variable {n m i : ℕ} {a : Vec}

theorem mass_adjacent (ha : feasible n m a) (hi : i < n) :
    mass n (bump a i) * slot a i =
      mass n (bump a (i+1)) * (slot a i+1) := by
  have hm := mem_range.mpr hi
  have he : (∏ j ∈ (range n).erase i, slot (bump a i) j) =
      ∏ j ∈ (range n).erase i, slot (bump a (i+1)) j := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨hne,hjn⟩ := mem_erase.mp hj
    have hp := ha.2 j (mem_range.mp hjn)
    rw [slot_bump hp,slot_bump hp]
    split_ifs <;> omega
  unfold mass
  rw [← mul_prod_erase (range n) (slot (bump a i)) hm,
    ← mul_prod_erase (range n) (slot (bump a (i+1))) hm,
    he,slot_bump (ha.2 i hi),slot_bump (ha.2 i hi),ite_eq_left le_rfl,ite_eq_right (by omega)]
  ring

theorem adjacent (ha : feasible n m a) (hi : i < n) :
    C n (m+1) (bump a i) * ((a i+1)*slot a i) =
    C n (m+1) (bump a (i+1)) * ((a (i+1)+1)*(slot a i+1)) := by
  have h₁ := formula _ _ _ (shape_bump ha.1 hi.le)
  have h₂ := formula _ _ _ (shape_bump ha.1 hi)
  rw [cost_bump a hi.le] at h₁
  rw [cost_bump a hi] at h₂
  apply Nat.eq_of_mul_eq_mul_right (cost_pos n a)
  nlinarith only [congrArg (· * slot a i) h₁,congrArg (· * (slot a i+1)) h₂,
    congrArg ((m+1).factorial * ·) (mass_adjacent ha hi)]

theorem prefer_left (ha : feasible n m a) (hi : i < n) (h : a i = a (i+1)) :
    C n (m+1) (bump a (i+1)) < C n (m+1) (bump a i) := by
  have he := adjacent ha hi
  rw [← h] at he
  have hp := (positive_iff ..).mpr (feasible_bump ha hi)
  have hl := Nat.mul_pos hp (show 0 < a i+1 by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=(a i+1)*slot a i)
  nlinarith only [he,hl]

theorem prefer_right (ha : feasible n m a) (hi : i < n) (h : a (i+1) < a i) :
    C n (m+1) (bump a i) ≤ C n (m+1) (bump a (i+1)) := by
  have hh : i ≤ pre a i := by
    cases i with
    | zero => omega
    | succ i =>
      have := ha.2 i (by omega)
      unfold slot at this;omega
  have hs : a i ≤ slot a i := by rw [slot,pre_step];omega
  have hl : (a (i+1)+1)*(slot a i+1) ≤ (a i+1)*slot a i := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < a i+1 by omega) (ha.2 i hi))
  rw [adjacent ha hi]
  exact Nat.mul_le_mul_left _ hl

end Fried
