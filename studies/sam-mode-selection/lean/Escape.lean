import Selection

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

def orbit (r : ℕ → ℝ) (u v : E) : ℕ → E
  | 0 => u
  | 1 => v
  | n+2 => P.raw (r n) (orbit r u v n) (orbit r u v (n+1))

theorem orbit_run (r : ℕ → ℝ) (u v : E) : P.Run r (P.orbit r u v) := by
  intro n
  rw [orbit]

def drift (R : ℝ) := P.c * P.L^2 / (P.μ + P.L) / (1 + 2*R)

theorem drift_pos {R : ℝ} (hr : 0 ≤ R) : 0 < P.drift R :=
  div_pos (div_pos (mul_pos P.cpos (sq_pos_of_pos P.Lpos)) (add_pos P.smooth P.Lpos))
    (by linarith)

theorem increment {p : E} (hp : ‖p‖ = 1) (hg : 2 ≤ P.h * P.L)
    {a R t : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ t) (ht : t ≤ R) :
    a + (1+2*t) * P.drift R ≤ (P.gain (P.scale (a • p)) P.L - 1) * a := by
  have hm := add_pos P.smooth P.Lpos
  have hs := P.scale_pos (a • p)
  have hu : P.scale (a • p) ≤ (P.μ + P.L)*a := by
    refine (P.scale_upper _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a), hp]
    nlinarith only [le_mul_of_one_le_right P.smooth.le ha]
  have H : P.c * P.L^2 / (P.μ + P.L) ≤ P.c / P.scale (a • p) * P.L^2 * a := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hm hs]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos P.cpos (sq_pos_of_pos P.Lpos)).le]
  have hd := mul_le_mul_of_nonneg_right (show 1+2*t ≤ 1+2*R by linarith)
    (P.drift_pos (hr.trans ht)).le
  unfold drift at hd
  rw [mul_div_cancel₀ _ (by linarith : 1+2*R ≠ 0)] at hd
  unfold gain drift
  linarith only [hd,H,mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ a)]

theorem escape {p : E} (he : P.H p = P.L • p) (hp : ‖p‖ = 1) (hg : 2 ≤ P.h * P.L)
    (hr : ∀ n, 0 ≤ r n) (ha : Antitone r) (hy : P.Path r y)
    (hu : y 0 = p) (hv : y 1 = p) (n : ℕ) :
    1 + (n:ℝ) * P.drift (r 0) ≤ ‖y (n+1)‖ := by
  let d := P.drift (r 0)
  have hd : 0 < d := P.drift_pos (hr 0)
  suffices ∃ a b : ℝ, y n = a • p ∧ y (n+1) = b • p ∧
      1 + ((n:ℝ)-1)*d ≤ a ∧ 1 + (n:ℝ)*d ≤ b by
    obtain ⟨a,b,_,he',_,hb⟩ := this
    rw [he',norm_smul,Real.norm_eq_abs,hp,mul_one]
    exact hb.trans (le_abs_self _)
  induction n with
  | zero => exact ⟨1,1,by simp [hu],by simp [hv],by push_cast; linarith,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,hu,hv,ha',hb⟩ := ih
    have hb' : 1 ≤ b := (le_add_of_nonneg_right (by positivity)).trans hb
    have he' : P.H (b • p) = P.L • (b • p) := by rw [map_smul,he,smul_comm b]
    let z := (P.gain (P.scale (b • p)) P.L - 1) * b + r n * a
    refine ⟨b,z/(1+r n),hv,?_,by push_cast; linarith,?_⟩
    · rw [hy n,step,hv,hu,P.eigen_force he']
      unfold z
      rw [div_eq_inv_mul]
      module
    · apply (le_div_iff₀ (by linarith [hr n] : 0 < 1+r n)).mpr
      have h := P.increment hp hg hb' (hr n) (ha (Nat.zero_le n))
      change b + (1 + 2*r n) * d ≤ _ at h
      unfold z
      push_cast
      linarith only [h,hb,mul_le_mul_of_nonneg_left ha' (hr n)]

theorem phase_norm (x : ℕ → E) (n : ℕ) : ‖phase x n‖ = ‖x n‖ := by
  simp [phase,norm_smul]

theorem bounded_iff (hr : ∀ n, 0 ≤ r n) (ha : Antitone r)
    {p : E} (he : P.H p = P.L • p) (hp : ‖p‖ = 1) :
    (∀ x, P.Run r x → ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) ↔ P.h * P.L < 2 := by
  constructor
  · intro hb
    by_contra! hg
    let x := P.orbit r p (-p)
    have hx : P.Run r x := P.orbit_run r p (-p)
    obtain ⟨B,hB⟩ := hb x hx
    have hd := P.drift_pos (hr 0)
    obtain ⟨n,hn⟩ := exists_nat_gt (B / P.drift (r 0))
    have h := P.escape he hp hg hr ha (P.run_phase hx)
      (by simp [phase,x,orbit]) (by simp [phase,x,orbit]) n
    rw [phase_norm] at h
    linarith only [h,hB (n+1),(div_lt_iff₀ hd).mp hn]
  · intro hg x hx
    obtain ⟨B,hB⟩ := P.bounded (sub_pos.mpr hg) hr ha (P.run_phase hx)
    exact ⟨B,fun n => by simpa only [Metric.mem_closedBall,dist_zero_right,phase_norm] using hB n⟩

end Model
end Bounce
