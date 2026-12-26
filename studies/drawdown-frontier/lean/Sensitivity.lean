import Recovery

/-! Sharp amplification of the inverse on strictly increasing paths. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

def survive (h : ℝ → ℝ) : ℝ → ℝ → List ℝ → ℝ
  | _, _, [] => 1
  | m, x, z :: p => win h m x z * survive h z z p

def Rising : ℝ → List ℝ → Prop
  | _, [] => True
  | m, z :: p => m < z ∧ Rising z p

theorem survive_pos (f : Floor h B) (s : State h B m x)
    (hx : h m < x) {p} (v : Plan B m p) : 0 < survive h m x p := by
  induction p generalizing m x with
  | nil => exact zero_lt_one
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    have hz := f z (s.1.trans_le lo) hi
    exact mul_pos (win_positive hx s.2.2.2 lo)
      (ih (m := z) (x := z) ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩ hz vp)

theorem inverse_bound (f : Floor h B) (s : State h B m x)
    (hx : h m < x) {p} (v : Plan B m p) {g : Payoff}
    (hg : ∀ u, u.length = p.length → |g u| ≤ 1) :
    |inverse h m x g p| ≤ 2 / survive h m x p - 1 := by
  induction p generalizing m x g with
  | nil =>
    simp only [inverse, survive]
    linarith [hg [] rfl]
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    have hz := f z (s.1.trans_le lo) hi
    have sz : State h B z z := ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩
    have d := win_positive hx s.2.2.2 lo
    have u := ih sz hz vp (g := fun q => g (z :: q)) (fun q hq => hg _ (by simp [hq]))
    have j := hg (List.replicate (p.length+1) m) (by simp)
    have e := sub_nonneg.mpr (win_bounds f s lo).2
    have b := survive_pos f sz hz vp
    rw [inverse, survive, abs_div, abs_of_pos d]
    apply (div_le_iff₀ d).mpr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg e]
    refine (add_le_add u (mul_le_mul_of_nonneg_left j e)).trans_eq ?_
    field_simp
    ring

theorem inverse_sharp (f : Floor h B) (s : State h B m x)
    (hx : h m < x) {p} (v : Plan B m p) (r : Rising m p) :
    inverse h m x (fun q => if q = p then 1 else -1) p = 2 / survive h m x p - 1 := by
  induction p generalizing m x with
  | nil => norm_num [inverse, survive]
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    obtain ⟨lt, rp⟩ := r
    have hz := f z (s.1.trans_le lo) hi
    have sz : State h B z z := ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩
    have d := win_positive hx s.2.2.2 lo
    have b := survive_pos f sz hz vp
    rw [inverse, survive]
    simp only [List.replicate_succ, List.cons.injEq, true_and, lt.ne,
      false_and, ↓reduceIte, ih sz hz vp rp]
    field_simp
    ring

end RecordLaw
