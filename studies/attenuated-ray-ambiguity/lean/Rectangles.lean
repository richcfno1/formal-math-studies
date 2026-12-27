import Zone
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace RayMask

def box (T : ℕ) (a b : ℤ) : Mask :=
  (Finset.range T) ×ˢ (Finset.Ico a b)

def leftLoss : List Channel → ℤ
  | [] => 0
  | d::l => max 0 (-d.1) + leftLoss l

def rightLoss : List Channel → ℤ
  | [] => 0
  | d::l => max 0 d.1 + rightLoss l

def excursion (l : List Channel) := (l.map (fun d => d.1.natAbs)).sum

theorem box_mem (n T : ℕ) (y a b : ℤ) :
    (n,y) ∈ box T a b ↔ n < T ∧ a ≤ y ∧ y < b := by
  simp [box]

theorem box_size (T : ℕ) (a b : ℤ) : (box T a b).card = T * (b-a).toNat := by
  simp [box]

theorem box_cut (T : ℕ) (a b : ℤ) (d : Channel) :
    cut (box T a b) d = box (T-1) (a + max 0 (-d.1)) (b - max 0 d.1) := by
  ext ⟨n,y⟩
  rw [mem_cut,next,box_mem,box_mem,box_mem]
  dsimp only
  omega

theorem box_core (T : ℕ) (a b : ℤ) (l : List Channel) :
    core (box T a b) l = box (T-l.length) (a+leftLoss l) (b-rightLoss l) := by
  induction l generalizing T a b with
  | nil => simp [core,leftLoss,rightLoss]
  | cons d l ih =>
    rw [core,box_cut,ih,List.length_cons,leftLoss,rightLoss]
    congr 1 <;> omega

theorem losses (l : List Channel) : leftLoss l + rightLoss l = (excursion l : ℤ) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [leftLoss,rightLoss]
    simp only [excursion,List.map_cons,List.sum_cons,Nat.cast_add] at *
    omega

theorem rectangle (T W : ℕ) (l : List Channel) :
    Module.finrank ℚ (ghosts (box T 0 W) l) =
      (T-l.length) * (W-excursion l) := by
  rw [dimension,box_core,box_size]
  have := losses l
  congr 1
  omega

theorem time_box (T : ℕ) (a b : ℤ) : Within (box T a b) (T-1) := by
  rintro ⟨n,y⟩ h
  rw [box_mem] at h
  exact Nat.le_sub_one_of_lt h.1

theorem solid_box (T : ℕ) (a b : ℤ) (l : List Channel) : ConvexFor (box T a b) l := by
  intro d _ r i j hi hj n hin hnj
  simp only [ray,box_mem] at hi hj ⊢
  refine ⟨by omega,?_⟩
  have ha : (i:ℤ) ≤ n := by omega
  have hb : (n:ℤ) ≤ j := by omega
  rcases le_total 0 d.1 with hd | hd
  · have := mul_le_mul_of_nonneg_right ha hd
    have := mul_le_mul_of_nonneg_right hb hd
    omega
  · have := mul_le_mul_of_nonpos_right ha hd
    have := mul_le_mul_of_nonpos_right hb hd
    omega

end RayMask
