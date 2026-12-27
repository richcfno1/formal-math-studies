import Basin
import Escape

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

theorem raw_formula (t : ℝ) (u v : E) :
    P.raw t u v = (1+t)⁻¹ •
      (v - P.h • P.H (v + (P.c / P.h / P.scale v) • P.H v) + t • u) := by
  have he : P.h * (P.c / P.h / P.scale v) = P.c / P.scale v := by
    rw [← mul_div_assoc,mul_div_cancel₀ _ P.hpos.ne']
  rw [raw,force,map_add,map_smul,smul_add P.h,← mul_smul P.h,he]

/-- In the window hL ≥ 1 a consecutive pair is a finite witness. -/
theorem certificate {u : E} (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y)
    (hu : Tendsto y atTop (𝓝 u)) (hs : P.stationary u)
    (hg : 2 < P.gain P.μ P.L) (hw : 1 ≤ P.h * P.L) :
    (∃ (p : E) (n : ℕ), P.H p = P.L • p ∧ 0 < ⟪y n,p⟫ ∧ 0 < ⟪y (n+1),p⟫) ↔
      u ≠ 0 ∧ P.ray u = P.L := by
  rw [← P.visible_iff hr hy hu hs hg]
  constructor
  · rintro ⟨p,n,he,h₀,h₁⟩
    exact ⟨p,n,he,h₀,h₁,fun i _ => hw.trans_lt (lt_add_of_pos_right _
      (mul_pos (div_pos P.cpos (P.scale_pos _)) (sq_pos_of_pos P.Lpos)))⟩
  · rintro ⟨p,n,he,h₀,h₁,_⟩
    exact ⟨p,n,he,h₀,h₁⟩

theorem finite_budget (hg : 0 < P.gap) (hr : ∀ n, 0 ≤ r n)
    (ha : Antitone r) (hy : P.Path r y) (N : ℕ) :
    (∑ i ∈ Finset.range N, P.h * P.m/2 * ‖y (i+2)-y (i+1)‖^2) ≤
      P.ledger r y 0 + P.offset := by
  refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => P.charge hr ha hy i)).trans ?_
  rw [Finset.sum_range_sub']
  linarith only [P.ledger_bound hg hr y N]

def unitModel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Model E where
  H := ContinuousLinearMap.id ℝ E
  m := 1
  L := 1
  h := 1
  c := 2
  μ := 1
  sym := by simp
  lower := by simp
  upper := by simp
  mpos := one_pos
  Lpos := one_pos
  hpos := one_pos
  cpos := by norm_num
  smooth := one_pos

/-- Unit Hessian. Starting in opposite phases of one direction selects a cycle of radius √3. -/
theorem example_unit [FiniteDimensional ℝ E] (p : E) (hp : ‖p‖ = 1)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) :
    ∃ u, Tendsto (phase ((unitModel E).orbit r p (-p))) atTop (𝓝 u) ∧ ‖u‖^2 = 3 := by
  let Q := unitModel E
  have hy := Q.run_phase (Q.orbit_run r p (-p))
  obtain ⟨u,hu,hs,_⟩ := Q.converge (by norm_num [gap,Q,unitModel]) hr ha hy
  have hc := Q.certificate hr hy hu hs (by norm_num [gain,Q,unitModel])
    (by norm_num [Q,unitModel])
  have h : 0 < ⟪p,p⟫ := by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  obtain ⟨hn,hl⟩ := hc.mp ⟨p,0,by simp [Q,unitModel],by simpa [phase,orbit] using h,
    by simpa [phase,orbit] using h⟩
  have hd := (Q.mode hn hs).2.2.2
  rw [hl] at hd
  norm_num [radius,Q,unitModel] at hd
  exact ⟨u,hu,hd⟩

end Model
end Bounce
