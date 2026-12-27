import SharpError
import Mathlib.Tactic.FieldSimp

/-!
Exact worst-case scalar modulus for entrywise noise and a pivot floor.
All error bounds here are on observed coordinates.
-/

noncomputable section
open LinearMap

namespace Response

def close (a b t : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ t ∧ |a-b| ≤ 1-t

theorem close_symm {a b t : ℝ} (h : close a b t) : close b a t :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1,
    by rw [abs_sub_comm]; exact h.2.2.2.2.2⟩

theorem one_sided {a b c d t u : ℝ} (h : close a b t) (k : close c d u) :
    a*c - b*d ≤ 1 - t*u := by
  obtain ⟨ha, ha', _, _, ht, hh⟩ := h
  obtain ⟨_, hc', hd, hd', _, hk⟩ := k
  have ht' : 0 ≤ 1-t := (abs_nonneg _).trans hh
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hd
  rcases le_total c d with hcd | hdc
  · nlinarith [abs_nonneg (c-d), mul_nonneg ht ((abs_nonneg _).trans hk),
      mul_nonneg (sub_nonneg.mpr hcd) ha, mul_nonneg (sub_nonneg.mpr hd') ht']
  · have he' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hdc),
      mul_nonneg (sub_nonneg.mpr hc') ht']

theorem close_mul {a b c d t u : ℝ} (h : close a b t) (k : close c d u) :
    close (a*c) (b*d) (t*u) := by
  have hh := one_sided h k
  have hh' := one_sided (close_symm h) (close_symm k)
  obtain ⟨ha, ha', hb, hb', ht, _⟩ := h
  obtain ⟨hc, hc', hd, hd', hu, _⟩ := k
  exact ⟨mul_nonneg ha hc, (mul_le_mul_of_nonneg_right ha' hc).trans (by rw [one_mul]; exact hc'), mul_nonneg hb hd,
    (mul_le_mul_of_nonneg_right hb' hd).trans (by rw [one_mul]; exact hd'), mul_nonneg ht hu, abs_le.mpr ⟨by linarith, hh⟩⟩

theorem close_pivot {s ε a b : ℝ} (hs : 0 < s) (he : 0 ≤ ε)
    (ha : s ≤ a) (hb : s ≤ b) (h : |a-b| ≤ ε) :
    close (s/a) (s/b) (s/(s+ε)) := by
  have hp (x y : ℝ) (hx : s ≤ x) (hy : s ≤ y) (hd : y-x ≤ ε) :
      s/x - s/y ≤ 1 - s/(s+ε) := by
    have hx' := hs.trans_le hx
    have hy' := hs.trans_le hy
    have ha' : 0 < s+ε := by linarith
    have hl : s/(x+ε) ≤ s/y := div_le_div_of_nonneg_left hs.le hy' (by linarith)
    refine le_trans (sub_le_sub_left hl (s/x)) ?_
    have he' : 0 < x+ε := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hx
      (show s+ε ≤ x+ε by linarith) ha'.le hx'.le) he]
  have ha' := hs.trans_le ha
  have hb' := hs.trans_le hb
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact ⟨div_nonneg hs.le ha'.le, (div_le_one ha').mpr ha,
    div_nonneg hs.le hb'.le, (div_le_one hb').mpr hb,
    div_nonneg hs.le (by linarith), abs_le.mpr
    ⟨by linarith [hp b a hb ha h₂], hp a b ha hb (by linarith)⟩⟩

variable {A : Type}

structure ScalarData (A : Type) where
  H : ℝ
  G : A → ℝ
  r : ℝ
  l : ℝ

def scalarModel (D : ScalarData A) : Model A ℝ ℝ ℝ where
  J := LinearMap.id
  K := D.H • LinearMap.id
  T a := (D.G a / D.H) • LinearMap.id
  x := D.r / D.H
  y := D.l • LinearMap.id

def scalarRecord (D : ScalarData A) : Record A ℝ ℝ :=
  ⟨D.H • LinearMap.id, fun a => D.G a • LinearMap.id, D.r, D.l • LinearMap.id⟩

theorem scalar_observed (D : ScalarData A) (h : 0 < D.H) :
    observe (scalarModel D) = scalarRecord D ∧ tight (scalarModel D) ∧
      ∀ n, identified (scalarModel D) n := by
  refine ⟨?_, full_minimum _ (fun x => ⟨x, rfl⟩) (fun _ _ he => mul_left_cancel₀ h.ne' he)⟩
  have hg : (observe (scalarModel D)).G = (scalarRecord D).G := by
    funext a
    ext
    simp [observe, scalarModel, scalarRecord, mul_div_cancel₀ _ h.ne']
  unfold observe scalarModel at hg ⊢
  simp only [scalarRecord, comp_id] at hg ⊢
  have hr : (D.H • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (D.r / D.H) = D.r :=
    mul_div_cancel₀ _ h.ne'
  rw [hg, hr]

def perturb (D F : ScalarData A) (s ε : ℝ) : Prop :=
  s ≤ D.H ∧ s ≤ F.H ∧ |D.H-F.H| ≤ ε ∧ close D.r F.r (1-ε) ∧ close D.l F.l (1-ε) ∧
    ∀ a, close (D.G a) (F.G a) (1-ε)

def stateValue (D : ScalarData A) (w : List A) :=
  run (scalarModel D) w (scalarModel D).x

theorem state_step (D : ScalarData A) (w : List A) (a : A) :
    stateValue D (a::w) = (D.G a / D.H) * stateValue D w := rfl

theorem scalar_bound {D F : ScalarData A} {s ε : ℝ} (hs : 0 < s) (he : 0 ≤ ε)
    (h : perturb D F s ε) (w : List A) :
    s^(w.length+1) * |answer (scalarModel D) w - answer (scalarModel F) w| ≤
      1 - (1-ε)^(w.length+2) * (s/(s+ε))^(w.length+1) := by
  obtain ⟨hd, hf, hh, hr, hl, hg⟩ := h
  have hp := close_pivot hs he hd hf hh
  have hc : close (s^(w.length+1) * stateValue D w) (s^(w.length+1) * stateValue F w)
      ((1-ε)^(w.length+1) * (s/(s+ε))^(w.length+1)) := by
    induction w with
    | nil =>
      have hm := close_mul hr hp
      change close (s^1 * (D.r / D.H)) (s^1 * (F.r / F.H)) ((1-ε)^1 * (s/(s+ε))^1)
      rw [pow_one, pow_one, pow_one]
      convert hm using 1 <;> ring
    | cons a w ih =>
      rw [state_step, state_step, List.length_cons, pow_succ, pow_succ (1-ε), pow_succ (s/(s+ε))]
      convert close_mul ih (close_mul (hg a) hp) using 1 <;> ring
  have h' : close (s^(w.length+1) * answer (scalarModel D) w)
      (s^(w.length+1) * answer (scalarModel F) w)
      ((1-ε)^(w.length+2) * (s/(s+ε))^(w.length+1)) := by
    change close (_ * (D.l * stateValue D w)) (_ * (F.l * stateValue F w)) _
    rw [pow_succ (1-ε)]
    convert close_mul hl hc using 1 <;> ring
  have h₀ := h'.2.2.2.2.2
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hs _)] at h₀
  exact h₀

def extreme (A : Type) (v h : ℝ) : ScalarData A :=
  ⟨h, fun _ => v, v, v⟩

theorem extreme_value (w : List A) (v h s : ℝ) :
    s^(w.length+1) * answer (scalarModel (extreme A v h)) w =
      v^(w.length+2) * (s/h)^(w.length+1) := by
  have hl : stateValue (extreme A v h) w = (v/h)^(w.length+1) := by
    induction w with
    | nil => exact (pow_one _).symm
    | cons a w ih => rw [state_step, ih, List.length_cons, pow_succ' _ (w.length+1)]; rfl
  change _ * (v * stateValue (extreme A v h) w) = _
  rw [hl, div_pow, div_pow, pow_succ v (w.length+1)]
  ring

theorem scalar_sharp (w : List A) {s ε : ℝ} (hs : 0 < s) (he : 0 ≤ ε)
    (he' : ε ≤ 1) :
    perturb (extreme A 1 s) (extreme A (1-ε) (s+ε)) s ε ∧
    s^(w.length+1) * |answer (scalarModel (extreme A 1 s)) w -
      answer (scalarModel (extreme A (1-ε) (s+ε))) w| =
        1 - (1-ε)^(w.length+2) * (s/(s+ε))^(w.length+1) := by
  have h : close 1 (1-ε) (1-ε) := by
    unfold close
    rw [abs_le]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hp : perturb (extreme A 1 s) (extreme A (1-ε) (s+ε)) s ε := by
    refine ⟨le_rfl, le_add_of_nonneg_right he, ?_, h, h, fun _ => h⟩
    change |s - (s+ε)| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hp, le_antisymm (scalar_bound hs he hp w) ?_⟩
  rw [← abs_of_pos (pow_pos hs (w.length+1)), ← abs_mul, mul_sub,
    extreme_value, extreme_value, div_self hs.ne', one_pow, one_pow, one_mul]
  exact le_abs_self _

end Response
