import Backward
import Witness

/-! Exact last-iterate objective gaps with prescribed proximal input radii. -/

namespace Prox
noncomputable section

/-- Attainment ranges over finite-dimensional real vector spaces. Each trace
starts at a minimizer. Its first perturbation can encode an initial distance. -/
def Attains (L : List Request) (G : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (M : List (Move ι)),
    ConvexObjective F ∧ Minimum F x ∧ Run F x L M ∧ F (finish x M) - F x = G

def Uniform (L : List Request) (C : ℝ) : Prop := ∀ G, Attains L G → G ≤ C

def Feasible (L : List Request) (Z : List ℝ) := Z.length = L.length ∧ Ordered 0 Z

theorem calibrated_upper {S : List Step} (hs : Fits 0 0 S) :
    Uniform (S.map request) (cost S) := by
  rintro G ⟨ι, inst, F, x, M, _, hx, hm, rfl⟩
  obtain ⟨hn, hu⟩ := gap_with_loss hx hs hm
  linarith

theorem calibrated_lower {S : List Step} (hs : Fits 0 0 S) :
    Attains (S.map request) (cost S) := by
  obtain ⟨ι, inst, F, M, hn, hm, hv⟩ := build S le_rfl le_rfl hs
  refine ⟨ι, inst, F, 0, M, supported_convex F hn.1, hn.2.1, scaled_run hm, ?_⟩
  simp [hn.2.2, hv]

theorem calibrated_sharp {S : List Step} (hs : Fits 0 0 S) (C : ℝ) :
    Uniform (S.map request) C ↔ cost S ≤ C := by
  exact ⟨fun h => h _ (calibrated_lower hs), fun h G hG => (calibrated_upper hs G hG).trans h⟩

theorem alignment {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    {S : List Step} {M : List (Move ι)}
    (hx : Minimum F x) (hs : Fits 0 0 S) (hm : Run F x (S.map request) M)
    (he : F (finish x M) - F x = cost S) : Aligned x 0 S M := by
  obtain ⟨hn, hu⟩ := gap_with_loss hx hs hm
  exact zero_loss (g := 0) hs hm (by linarith)

theorem score_bound {S : List Step} (hs : Fits 0 0 S) (Z : List ℝ)
    (hz : Feasible (S.map request) Z) :
    score (S.map request) Z + distance S Z ≤ cost S := by
  simpa using score_stability hs le_rfl le_rfl hz.2 (by simpa using hz.1)

theorem profile_unique {S : List Step} (hs : Fits 0 0 S) (Z : List ℝ)
    (hz : Feasible (S.map request) Z) :
    score (S.map request) Z = cost S ↔ Z = S.map Step.t := by
  constructor
  · intro he
    exact distance_zero (by simpa using hz.1)
      (by linarith only [he, score_bound hs Z hz, distance_nonneg S Z])
  · rintro rfl
    simpa using fits_score hs

/-- A scalar dual formula and simultaneous attainment of the two maxima. -/
theorem exact_profile (L : List Request) :
    ∃ Z : List ℝ, Feasible L Z ∧ Attains L (score L Z) ∧ Uniform L (score L Z) ∧
      ∀ Y, Feasible L Y → score L Y ≤ score L Z ∧ (score L Y = score L Z ↔ Y = Z) := by
  obtain ⟨S, rfl, hs⟩ := calibrate L
  refine ⟨S.map Step.t, ⟨by simp, fits_order hs⟩, ?_⟩
  have he : score (S.map request) (S.map Step.t) = cost S := by simpa using fits_score hs
  rw [he]
  refine ⟨calibrated_lower hs, calibrated_upper hs, fun Y hy => ⟨?_, profile_unique hs _ hy⟩⟩
  exact (le_add_of_nonneg_right (distance_nonneg S Y)).trans (score_bound hs Y hy)

theorem dual_iff (L : List Request) (C : ℝ) :
    Uniform L C ↔ ∀ Z, Feasible L Z → score L Z ≤ C := by
  obtain ⟨Z, hz, ha, hu, hm⟩ := exact_profile L
  exact ⟨fun h Y hy => (hm Y hy).1.trans (h _ ha), fun h G hg => (hu _ hg).trans (h _ hz)⟩

/-- A block whose every nonempty prefix has mean at least its overall
mean behaves exactly like one proximal step with all the input radii added. -/
theorem pooled_iff (L : List Request) (t : ℝ) (ht : 0 ≤ t) (he : Eligible t L)
    (hb : t * duration L = half L) (C : ℝ) :
    Uniform L C ↔ duration L * t ^ 2 ≤ C := by
  obtain ⟨S, hS, hs, hv⟩ := piece L t 0 ht
    (fun U V h => by simpa using he U V h)
    (by simpa using hb) (fun _ => rfl) [] rfl
  rw [List.append_nil] at hs
  simpa only [hS, hv] using calibrated_sharp (fits_start hs ht) C

/-- The first error can be the only nonzero one. -/
theorem initial_only (u : Request) (L : List Request) (hz : half L = 0) (C : ℝ) :
    Uniform (u :: L) C ↔ u.radius ^ 2 / (4 * duration (u :: L)) ≤ C := by
  let t := half (u :: L) / duration (u :: L)
  have hd : 0 < duration (u :: L) := duration_pos (by simp)
  have h₀ : 0 ≤ t := div_nonneg (half_nonneg _) hd.le
  have hb : t * duration (u :: L) = half (u :: L) := div_mul_cancel₀ _ hd.ne'
  have he : Eligible t (u :: L) := by
    intro U V hh
    cases U with
    | nil => simp [half, duration]
    | cons v U =>
      simp only [List.cons_append, List.cons.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rw [half_append] at hz
      have hv : half V = 0 := by linarith only [hz, half_nonneg U, half_nonneg V]
      have hx : 0 ≤ duration V := by
        by_cases hh : V = []
        · simp [duration, hh]
        exact (duration_pos hh).le
      rw [← List.cons_append, duration_append, half_append, hv] at hb
      linarith only [hb, mul_nonneg h₀ hx]
  have hu : half (u :: L) = u.radius / 2 := by
    rw [show u :: L = [u] ++ L from rfl, half_append, hz]
    simp [half]
  rw [pooled_iff _ _ h₀ he hb]
  have hv : duration (u :: L) * t ^ 2 = u.radius ^ 2 / (4 * duration (u :: L)) := by
    unfold t
    rw [hu]
    field_simp
    ring
  rw [hv]

/-- Eliminating the slope variable gives the direct proximal-input model. -/
theorem step_iff {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ) (hf : ConvexObjective F)
    (u : Request) (x y : ι → ℝ) :
    (∃ g, Supports F y g ∧ sq (shock u.a x y g) ≤ u.radius ^ 2) ↔
      ∃ e, sq e ≤ u.radius ^ 2 ∧ Proximal F u.a (x + e) y := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨_, he, (proximal_iff F hf u.a u.pos x y g).mpr hg⟩
  · rintro ⟨e, he, hp⟩
    let g := fun i => (x i + e i - y i) / u.a
    have hg : shock u.a x y g = e := by
      funext i
      simp only [shock, g, mul_div_cancel₀ _ u.pos.ne']
      ring
    exact ⟨g, (proximal_iff F hf u.a u.pos x y g).mp (by rwa [hg]), by rwa [hg]⟩

/-- Two equal shocks separated by one exact step. -/
def separated (R : ℝ) (h : 0 ≤ R) : List Request :=
  [⟨1, R, zero_lt_one, h⟩, ⟨1, 0, zero_lt_one, le_rfl⟩, ⟨1, R, zero_lt_one, h⟩]

theorem separated_value (R : ℝ) (h : 0 ≤ R) :
    Uniform (separated R h) (3 * R ^ 2 / 8) ∧ Attains (separated R h) (3 * R ^ 2 / 8) := by
  let S : List Step := [⟨1, 2, R / 4, zero_lt_one, by norm_num, by positivity⟩,
    ⟨1, 0, R / 4, zero_lt_one, le_rfl, by positivity⟩,
    ⟨1, 1, R / 2, zero_lt_one, zero_le_one, by positivity⟩]
  have hs : Fits 0 0 S := by norm_num [S, Fits]; constructor <;> linarith
  have he : S.map request = separated R h := by
    simp only [S, separated, List.map_cons, List.map_nil, request,
      show (2:ℝ) * 2 * (R / 4) = R by ring, show (2:ℝ) * 1 * (R / 2) = R by ring,
      mul_zero, zero_mul]
  have hc : cost S = 3 * R ^ 2 / 8 := by simp [S, cost]; ring
  rw [← he, ← hc]
  exact ⟨calibrated_upper hs, calibrated_lower hs⟩

/-- Three scalar supports used in a different order. If successive slopes
have opposite signs, the minimum itself gives the better comparison. -/
theorem scalar_estimate (F : (Unit → ℝ) → ℝ) (x : Unit → ℝ)
    (a b c : Move Unit) (R : ℝ) (hr : 0 ≤ R) (hx : Minimum F x)
    (hm : Run F x (separated R hr) [a, b, c]) :
    F c.y - F x ≤ R ^ 2 / 3 := by
  simp only [separated, Run] at hm
  obtain ⟨ha, h₁, hb, h₂, hc, h₃, _⟩ := hm
  have ha' := ha b.y
  have hb' := hb x
  have hc' := hc a.y
  have hx' := hc x
  simp [dot, sq, shock] at h₁ h₂ h₃ ha' hb' hc' hx'
  have hs : b.g () * (b.y () - x ()) ≥ 0 := by linarith only [hb', hx b.y]
  have hzero : b.y () - a.y () + b.g () = 0 := by
    exact h₂
  rcases le_or_gt 0 (b.g () * c.g ()) with h | h
  · let u := b.g ()
    let v := c.g ()
    have hbase : F c.y - F x ≤
        u * (a.y () - x () + a.g ()) + v * (c.y () - b.y () + c.g ()) -
          (u ^ 2 + u * v + v ^ 2) := by
      dsimp only [u, v]
      linarith only [ha', hb', hc', congrArg (fun z : ℝ => z * a.g ()) hzero,
        congrArg (fun z : ℝ => z * b.g ()) hzero, congrArg (fun z : ℝ => z * c.g ()) hzero]
    have hy (z e : ℝ) (he : e ^ 2 ≤ R ^ 2) : z * e ≤ |z| * R :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by rwa [sq_abs]) hr) (abs_nonneg _))
    have huv : |u| * |v| = u * v := by rw [← abs_mul, abs_of_nonneg h]
    have hp := sq_nonneg (3 * (|u| + |v|) - 2 * R)
    have hd := sq_nonneg (|u| - |v|)
    linarith only [hbase, hy u _ h₁, hy v _ h₃, hp, hd, huv, sq_abs u, sq_abs v]
  · have hsign : c.g () * (b.y () - x ()) ≤ 0 := by
      by_contra! hp
      linarith only [mul_nonneg hs (sq_nonneg (c.g ())), mul_neg_of_neg_of_pos h hp]
    linarith only [hsign, hx', h₃, sq_nonneg (c.y () - b.y () - c.g ()), sq_nonneg R]

theorem scalar_bound (R : ℝ) (hr : 0 ≤ R) (F : (Unit → ℝ) → ℝ) (x : Unit → ℝ)
    (M : List (Move Unit)) (hx : Minimum F x) (hm : Run F x (separated R hr) M) :
    F (finish x M) - F x ≤ R ^ 2 / 3 := by
  rcases M with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
    first | exact scalar_estimate F x a b c R hr hx hm | simp [separated, Run] at hm

def ramp (R : ℝ) (x : Unit → ℝ) : ℝ := R / 3 * max (x ()) 0

theorem ramp_support (R : ℝ) (hr : 0 ≤ R) (x : Unit → ℝ) (hx : 0 ≤ x ()) :
    Supports (ramp R) x (fun _ => R / 3) := by
  intro y
  simp [dot, ramp, max_eq_left hx]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (y ()) 0) hr]

theorem ramp_min (R : ℝ) (hr : 0 ≤ R) : Minimum (ramp R) 0 := by
  intro y
  simp only [ramp, Pi.zero_apply, max_self, mul_zero]
  exact mul_nonneg (by positivity) (le_max_right _ _)

theorem scalar_attained (R : ℝ) (hr : 0 ≤ R) :
    ConvexObjective (ramp R) ∧ Minimum (ramp R) 0 ∧
      ∃ M, Run (ramp R) 0 (separated R hr) M ∧ ramp R (finish 0 M) - ramp R 0 = R ^ 2 / 3 := by
  refine ⟨?_, ramp_min R hr, ?_⟩
  · apply supported_convex
    intro x
    rcases le_total 0 (x ()) with h | h
    · exact ⟨_, ramp_support R hr x h⟩
    · refine ⟨0, ?_⟩
      intro y
      simp [dot, ramp, max_eq_right h]
      exact mul_nonneg (by positivity) (le_max_right _ _)
  · let m := fun z : ℝ => (⟨fun _ => z, fun _ => R / 3⟩ : Move Unit)
    refine ⟨[m (2 * R / 3), m (R / 3), m R], ?_, ?_⟩
    · simp only [Run, separated, m]
      refine ⟨ramp_support _ hr _ (by positivity), ?_,
        ramp_support _ hr _ (by positivity), ?_, ramp_support _ hr _ hr, ?_, trivial⟩
      all_goals simp [shock, sq]
      all_goals linarith
    · simp [m, finish, ramp, max_eq_left hr]
      ring

end
end Prox
