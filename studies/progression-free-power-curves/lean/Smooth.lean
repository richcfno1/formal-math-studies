import Rise
namespace Curved
noncomputable section
open Filter Asymptotics
open scoped Topology

def Twice (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0<x → DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x

def Slow (g : ℝ → ℝ) : Prop :=
  ∃ α : ℝ, 0<α ∧ deriv (deriv g) =O[atTop] (fun x : ℝ => 1/x^α)

theorem once (p : ℝ) (N : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (curve p N) (p*(x+N)^(p-1)) x := by
  have u := ((hasDerivAt_id' x).add_const (N:ℝ)).rpow_const (p:=p)
    (Or.inl (by dsimp;positivity))
  rw [one_mul] at u
  exact u

theorem twice (p : ℝ) (N : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (deriv (curve p N)) (p*((p-1)*(x+N)^(p-2))) x := by
  have u := (once (p-1) N hx).const_mul p
  rw [show p-1-1=p-2 by ring] at u
  apply u.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (once p N hy).deriv

theorem smooth (p : ℝ) (N : ℕ) : Twice (curve p N) :=
  fun _ hx => ⟨(once p N hx).differentiableAt,(twice p N hx).differentiableAt⟩

theorem decay {p : ℝ} (hp : 1<p) (hl : p<2) (N : ℕ) : Slow (curve p N) := by
  refine ⟨2-p,by linarith,isBigO_iff.mpr ⟨p*(p-1),?_⟩⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have h₁ : 0<p-1 := by linarith
  have h₂ : 0<p := by linarith
  rw [(twice p N hx).deriv,show p-2= -(2-p) by ring,Real.rpow_neg (by positivity),
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity),←mul_assoc,one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←one_div,←one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow hx.le (le_add_of_nonneg_right (Nat.cast_nonneg N)) (by linarith))

end
end Curved
