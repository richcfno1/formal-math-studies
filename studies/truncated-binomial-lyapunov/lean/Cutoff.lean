import Rates

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def cutoff (κ : ℝ) (i : ℕ) := ⌊(i:ℝ)/κ⌋₊

variable {κ : ℝ}

theorem floors (a : 1 ≤ κ) (i : ℕ) :
    cutoff κ i ≤ i ∧ κ*cutoff κ i ≤ (i:ℝ) ∧ (i:ℝ)<κ*(cutoff κ i+1) := by
  have h : 0<κ := by linarith
  have b := Nat.floor_le (show 0≤(i:ℝ)/κ by positivity)
  have c := Nat.lt_floor_add_one ((i:ℝ)/κ)
  unfold cutoff
  rw [le_div_iff₀ h] at b
  rw [div_lt_iff₀ h] at c
  refine ⟨?_,by linarith,by linarith⟩
  have u : (⌊(i:ℝ)/κ⌋₊:ℝ) ≤ (i:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) ⌊(i:ℝ)/κ⌋₊]
  exact_mod_cast u

theorem above (a : 1 ≤ κ) (b : κ ≤ 2) : Rate (cutoff κ) (6*4096^2) := by
  apply wide_rate
  intro i
  obtain ⟨d,_,e⟩ := floors a i
  refine ⟨?_,d⟩
  have z : (i:ℝ)<2*(cutoff κ i:ℝ)+2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (cutoff κ i)]
  have t : i<2*cutoff κ i+2 := by exact_mod_cast z
  omega

def factor (κ : ℝ) := 1+1/(κ-2)

theorem factor_id (a : 2<κ) : 1≤factor κ ∧ (factor κ-1)*κ=2*factor κ-1 := by
  have h : 0<κ-2 := by linarith
  unfold factor
  constructor
  · linarith [one_div_pos.mpr h]
  field_simp
  ring

theorem narrow_rows (a : 2<κ) (i : ℕ) : Narrow (factor κ) i (cutoff κ i) := by
  obtain ⟨h,e⟩ := factor_id a
  obtain ⟨d,u,_⟩ := floors (by linarith : 1≤κ) i
  refine ⟨h,d,?_⟩
  linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h),
    congrArg (fun x : ℝ => x*(cutoff κ i:ℝ)) e]

theorem below (a : 2<κ) :
    Rate (cutoff κ) (16*(32*factor κ)^4*(8*factor κ*(2*κ))^2) := by
  apply narrow_rate (J:=κ) (narrow_rows a) (by linarith) (by linarith)
  intro i b
  have h : 0<κ := by linarith
  have d : 1≤cutoff κ i := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ h];linarith)
  refine ⟨d,?_⟩
  have g := (floors (by linarith : 1≤κ) i).2.2
  have e : 1≤(cutoff κ i:ℝ) := by exact_mod_cast d
  nlinarith

end
end Bins
