import Selection

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable (P : Model E)
variable {r : ℕ → ℝ} {y : ℕ → E}

theorem same_sign {b d : ℕ → ℝ} {N : ℕ} (hr : ∀ n, 0 ≤ r n)
    (hs : ∀ n, (1+r n) * d (n+2) = (b n - 1)*d (n+1) + r n * d n)
    (hb : ∀ n ≥ N, 1 < b n) (hd : 0 < d N) (hd' : 0 < d (N+1)) :
    ∀ n ≥ N, 0 < d n ∧ 0 < d (n+1) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact ⟨hd,hd'⟩
  | succ n hn ih =>
    have h : 0 < (1+r n)*d (n+2) := (hs n).symm ▸
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (hb n hn)) ih.2)
        (mul_nonneg (hr n) ih.1.le)
    exact ⟨ih.2,pos_of_mul_pos_right h (by linarith [hr n])⟩

def visible (y : ℕ → E) (l : ℝ) : Prop :=
  ∃ (p : E) (N : ℕ), P.H p = l • p ∧ 0 < ⟪y N,p⟫ ∧ 0 < ⟪y (N+1),p⟫ ∧
    ∀ n ≥ N, 1 < P.gain (P.scale (y (n+1))) l

theorem visible_gain {u : E} {l : ℝ} (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y)
    (hu : Tendsto y atTop (𝓝 u)) (hs : P.stationary u) (hv : P.visible y l) :
    P.gain (P.scale u) l ≤ 2 := by
  by_contra! hg
  obtain ⟨p,N,he,h₀,h₁,hb⟩ := hv
  have ht := P.gain_limit (l := l) (P.scale_pos u) ((P.continuous_scale.tendsto u).comp hu)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually_const_lt hg)
  have hd := same_sign (d := fun n => ⟪y n,p⟫) hr (P.scalar he hr hy) hb h₀ h₁
    (max N M) (le_max_left ..)
  exact hg.not_ge (P.barrier he hr hy hu hs (N := max N M)
    (fun n hn => (hM n ((le_max_right ..).trans hn)).le) hd.1 hd.2)

theorem visible_iff {u : E} (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y)
    (hu : Tendsto y atTop (𝓝 u)) (hs : P.stationary u) (hg : 2 < P.gain P.μ P.L) :
    P.visible y P.L ↔ u ≠ 0 ∧ P.ray u = P.L := by
  refine ⟨fun h => P.identify hs hg (P.visible_gain hr hy hu hs h),?_⟩
  rintro ⟨hn,hl⟩
  have ht := P.gain_limit (l := P.L) (P.scale_pos u) ((P.continuous_scale.tendsto u).comp hu)
  have hh : 1 < P.gain (P.scale u) P.L := by
    rw [← hl,P.stationary_gain hn hs]
    norm_num
  have hp : 0 < ⟪u,u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually_const_lt hh).and
    ((hu.inner (𝕜 := ℝ) tendsto_const_nhds).eventually_const_lt hp))
  exact ⟨u,N,by rw [P.stationary_eigen hn hs,hl],(hN N le_rfl).2,
    (hN (N+1) (Nat.le_succ _)).2, fun n hn' => (hN n hn').1⟩

theorem opposed {p : E} {l : ℝ} {n : ℕ} (he : P.H p = l • p)
    (hv : ¬ P.visible y l) (hb : ∀ i ≥ n, 1 < P.gain (P.scale (y (i+1))) l) :
    ⟪y n,p⟫ * ⟪y (n+1),p⟫ ≤ 0 := by
  by_contra! h
  rcases mul_pos_iff.mp h with h|h
  · exact hv ⟨p,n,he,h.1,h.2,hb⟩
  · exact hv ⟨-p,n,by simp [he], by simpa using h.1, by simpa using h.2,hb⟩

theorem suppressed {p : E} {l : ℝ} {n : ℕ} (he : P.H p = l • p)
    (hr : ∀ n, 0 ≤ r n) (hy : P.Path r y) (hv : ¬ P.visible y l)
    (hb : ∀ i ≥ n, 1 < P.gain (P.scale (y (i+1))) l) :
    |⟪y (n+2),p⟫| ≤ (r n / (1 + r n)) * |⟪y n,p⟫| := by
  have ho := P.opposed (n := n+1) he hv (fun i hi => hb i ((Nat.le_succ _).trans hi))
  have hs := P.scalar he hr hy n
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hb n le_rfl).le) ho
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (⟪y n,p⟫ * ⟪y (n+2),p⟫)) (hr n)
  rw [abs_mul] at ha
  by_cases h : ⟪y (n+2),p⟫ = 0
  · rw [h, abs_zero]
    exact mul_nonneg (div_nonneg (hr n) (by linarith [hr n])) (abs_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith [hr n] : 0 < 1 + r n)]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
  rw [mul_right_comm, ← sq, sq_abs]
  linarith only [ha, ht, congrArg (fun z => z * ⟪y (n+2),p⟫) hs]

end Model
end Bounce
