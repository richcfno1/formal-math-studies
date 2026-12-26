import Forward

/-! A backward affine lower bound with an explicit nonnegative defect. -/

namespace Prox
noncomputable section

variable {ι : Type} [Fintype ι]

/-- r is the effective time surplus after the current step. -/
def blend (r a : ℝ) (g v : ι → ℝ) :=
  fun i => (a * g i + 2 * r * v i) / (a + 2 * r)

omit [Fintype ι] in
theorem blend_eq {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (g v : ι → ℝ) (i : ι) :
    (a + 2 * r) * blend r a g v i = a * g i + 2 * r * v i :=
  mul_div_cancel₀ _ (by positivity)

theorem mix_plane {F : (ι → ℝ) → ℝ} {y g v : ι → ℝ} {k r a : ℝ}
    (hg : Supports F y g) (hv : Plane F y v k) (hr : 0 ≤ r) (ha : 0 < a) :
    Plane F y (blend r a g v) k := by
  intro z
  have he : (a + 2 * r) * dot (blend r a g v) (z - y) =
      a * dot g (z - y) + 2 * r * dot v (z - y) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, blend_eq hr ha]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < a + 2 * r by positivity)
  linarith only [he, mul_le_mul_of_nonneg_left (hg z) ha.le,
    mul_le_mul_of_nonneg_left (plane_contact hv) ha.le, mul_le_mul_of_nonneg_left (hv z) hr]

theorem move_plane {F : (ι → ℝ) → ℝ} {y u : ι → ℝ} {k : ℝ}
    (h : Plane F y u k) (x : ι → ℝ) : Plane F x u (k + dot u (x - y)) := by
  intro z
  have he : dot u (x - y) + dot u (z - x) = dot u (z - y) := by
    rw [dot, dot, dot, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [add_assoc, he]
  exact h z

def slack (d : Step) (u e : ι → ℝ) := d.h * (sq u + d.t ^ 2) - dot u e

/-- The slack splits into unused budget and directional error without
taking a square root. -/
theorem slack_identity (d : Step) (u e : ι → ℝ) :
    4 * d.h * slack d u e = (request d).radius ^ 2 - sq e +
      sq (fun i => e i - 2 * d.h * u i) := by
  have he : sq (fun i => e i - 2 * d.h * u i) =
      sq e - 4 * d.h * dot u e + 4 * d.h ^ 2 * sq u := by
    simp only [sq, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, slack, request]
  ring

theorem slack_nonneg (d : Step) (u e : ι → ℝ) (he : sq e ≤ (request d).radius ^ 2) :
    0 ≤ slack d u e := by
  rcases d.hn.eq_or_lt with h | h
  · simp only [request, ← h, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at he
    have hz := sq_zero (le_antisymm he (sq_nn _))
    simp [slack, dot, hz, ← h]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * d.h by positivity)
  rw [mul_zero, slack_identity]
  exact add_nonneg (sub_nonneg.mpr he) (sq_nn _)

/-- Per-coordinate square completion. The angle between adjacent
backward slopes is unrestricted. -/
theorem transfer {r : ℝ} (d : Step) (hr : 0 ≤ r + d.h - d.a)
    (x y g v : ι → ℝ) :
    let t := r + d.h - d.a
    let u := blend t d.a g v
    dot u (x - y) - r * sq u + d.h * d.t ^ 2 =
      -t * sq v + t * sq (v - u) + slack d u (shock d.a x y g) := by
  let t := r + d.h - d.a
  let u := blend t d.a g v
  have ht : dot u (x - y) - r * sq u =
      -t * sq v + t * sq (v - u) + d.h * sq u - dot u (shock d.a x y g) := by
    simp only [sq, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : (d.a + 2 * t) * u i = d.a * g i + 2 * t * v i :=
      blend_eq hr d.pos g v i
    simp only [shock, Pi.sub_apply]
    unfold t at he ⊢
    linarith only [congrArg (fun a : ℝ => a * u i) he]
  dsimp only [slack]
  dsimp only [u, t] at ht
  linarith only [ht]

/-- Backward slope and accumulated loss, computed using only the trace.
The fallback is the incoming subgradient, used only for an empty suffix. -/
def sweep (x g₀ : ι → ℝ) (r : ℝ) :
    List Step → List (Move ι) → (ι → ℝ) × ℝ
  | d :: S, w :: M =>
    let t := r + d.h - d.a
    let B := sweep w.y w.g t S M
    let u := blend t d.a w.g B.1
    (u, B.2 + (t * sq (B.1 - u) + slack d u (shock d.a x w.y w.g)))
  | _, _ => (g₀, 0)

theorem backward {F : (ι → ℝ) → ℝ} {x g : ι → ℝ} {r b : ℝ}
    {S : List Step} {M : List (Move ι)}
    (hg : Supports F x g) (hs : Fits r b S) (hm : Run F x (S.map request) M) :
    let B := sweep x g r S M
    0 ≤ B.2 ∧ ∃ k, Plane F x B.1 k ∧
      F (finish x M) + B.2 ≤ k - r * sq B.1 + cost S - r * b ^ 2 := by
  induction S generalizing r b x g M with
  | nil =>
    rw [Fits] at hs
    cases M with
    | nil =>
      refine ⟨le_rfl, F x, hg, ?_⟩
      simp [cost, sweep, hs, finish]
    | cons => contradiction
  | cons d S ih =>
    cases M with
    | nil => contradiction
    | cons w M =>
      rw [Fits] at hs
      rw [List.map_cons, Run] at hm
      let t := r + d.h - d.a
      let B := sweep w.y w.g t S M
      let u := blend t d.a w.g B.1
      obtain ⟨hB, k, hk, hv⟩ := ih hm.1 hs.2.2.2 hm.2.2
      have hp := move_plane (mix_plane hm.1 hk hs.2.1 d.pos) x
      have h₁ := slack_nonneg d u (shock d.a x w.y w.g) hm.2.1
      have h₂ := mul_nonneg hs.2.1 (sq_nn (B.1 - u))
      refine ⟨add_nonneg hB (add_nonneg h₂ h₁), _, hp, ?_⟩
      have he : r * b ^ 2 = r * d.t ^ 2 := by
        rcases hs.2.2.1 with he | he
        · rw [he]
        · simp [he]
      have ht := transfer d hs.2.1 x w.y w.g B.1
      have hc : cost (d :: S) = d.a * d.t ^ 2 + cost S := by simp [cost]
      rw [hc, he]
      dsimp only [sweep, finish, u, B, t] at ht hv ⊢
      linarith only [ht, hv]

theorem gap_with_loss {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    {S : List Step} {M : List (Move ι)}
    (hx : Minimum F x) (hs : Fits 0 0 S) (hm : Run F x (S.map request) M) :
    0 ≤ (sweep x 0 0 S M).2 ∧
    F (finish x M) - F x + (sweep x 0 0 S M).2 ≤ cost S := by
  obtain ⟨h, k, hk, hi⟩ := backward (minimum_support hx) hs hm
  exact ⟨h, by linarith only [hi, plane_contact hk]⟩

/-- Equality forces full budgets, directional alignment and identical
backward slopes wherever the effective time surplus is positive. -/
def Aligned (x : ι → ℝ) (r : ℝ) : List Step → List (Move ι) → Prop
  | d :: S, w :: M =>
    let t := r + d.h - d.a
    let v := (sweep w.y w.g t S M).1
    let u := blend t d.a w.g v
    let e := shock d.a x w.y w.g
    sq e = (request d).radius ^ 2 ∧ (∀ i, e i = 2 * d.h * u i) ∧
      (0 < t → v = u) ∧ Aligned w.y t S M
  | [], [] => True
  | _, _ => False

theorem zero_loss {F : (ι → ℝ) → ℝ} {x g : ι → ℝ} {r b : ℝ}
    {S : List Step} {M : List (Move ι)}
    (hs : Fits r b S) (hm : Run F x (S.map request) M)
    (hz : (sweep x g r S M).2 = 0) : Aligned x r S M := by
  induction S generalizing r b x g M with
  | nil =>
    cases M with
    | nil => trivial
    | cons => contradiction
  | cons d S ih =>
    cases M with
    | nil => contradiction
    | cons w M =>
      rw [Fits] at hs
      rw [List.map_cons, Run] at hm
      let t := r + d.h - d.a
      let B := sweep w.y w.g t S M
      let u := blend t d.a w.g B.1
      let e := shock d.a x w.y w.g
      have h₀ : 0 ≤ B.2 := (backward hm.1 hs.2.2.2 hm.2.2).1
      have he : sq e ≤ (request d).radius ^ 2 := hm.2.1
      have h₁ := slack_nonneg d u e he
      have h₂ : 0 ≤ t * sq (B.1 - u) := mul_nonneg hs.2.1 (sq_nn _)
      change B.2 + (t * sq (B.1 - u) + slack d u e) = 0 at hz
      have h₃ := slack_identity d u e
      rw [show slack d u e = 0 by linarith, mul_zero] at h₃
      have hsq := sq_nn (fun i => e i - 2 * d.h * u i)
      refine ⟨show sq e = _ from by linarith, ?_, ?_,
        ih (g := w.g) hs.2.2.2 hm.2.2 (show B.2 = 0 from by linarith)⟩
      · intro i
        exact sub_eq_zero.mp (sq_zero (u := fun j => e j - 2 * d.h * u j) (by linarith) i)
      · intro ht
        have heq : t * sq (B.1 - u) = 0 := by linarith
        exact sub_eq_zero.mp (funext (sq_zero ((mul_eq_zero.mp heq).resolve_left ht.ne')))

end
end Prox
