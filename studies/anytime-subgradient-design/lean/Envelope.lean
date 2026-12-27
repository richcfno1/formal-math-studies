import Design

/-! Bounds on the sum of the normalized steps by comparison with
truncated harmonic sums. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}
open Real

theorem work_nonneg (hb : Shape N b) (hn : i ≤ N) : 0 ≤ work b i :=
  sum_nonneg fun j hj => (step_positive hb (i:=j+1) (by omega) (le_trans (mem_range.mp hj) hn)).le

theorem flat_cap (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) :
    b i ≤ 2*√(work b N/N) := by
  rcases hn.eq_or_lt with rfl|h
  · rw [hb.1]
    linarith [root_floor hi (work_floor hb hi),sqrt_nonneg (work b i/i)]
  rw [hb.2 i hi h]
  apply (min_le_right _ _).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (sub_le_self _ (work_nonneg hb h.le)) (by positivity))) (by norm_num)

theorem short_tail (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) (hl : b i < 1/(i:ℝ)) :
    i < N ∧ 2*i < N ∧ 1/2 ≤ tail b N i ∧ b i = 2*√(tail b N i/N) := by
  have hp := index_pos (hi.trans hn)
  have hp' := index_pos hi
  have hi' : i < N := hn.lt_of_ne (by rintro rfl; exact hl.ne hb.1)
  have he := hb.2 i hi hi'
  have h₂ : 2*√(tail b N i/N) < 1/(i:ℝ) := by
    by_contra! h
    rw [min_eq_left h] at he
    exact hl.ne he
  have h₃ := root_floor (hi.trans hn) (tail_floor hb hi')
  have h₄ : 2/(N:ℝ) < 1/(i:ℝ) := by
    rw [show (2:ℝ)/N = 2*(1/N) by ring]
    linarith
  have h₅ : 2*i < N := by
    have h₆ : (2:ℝ)*i < N := by linarith [(div_lt_div_iff₀ hp hp').mp h₄]
    exact_mod_cast h₆
  refine ⟨hi',h₅,?_,he.trans (min_eq_right h₂.le)⟩
  apply le_trans _ (sum_lower b hn (fun j hj hj' => (shape_floor hb (by omega) hj').1))
  rw [mul_comm,← mul_div_assoc,mul_one,le_div_iff₀ hp]
  linarith [(show (2:ℝ)*i < N by exact_mod_cast h₅)]

theorem prefix_bound (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) (hl : b i < 1/(i:ℝ)) :
    work b i ≤ 3 := by
  have hp := index_pos (hi.trans hn)
  obtain ⟨_,_,ht,he⟩ := short_tail hb hi hn hl
  have hi' := index_pos hi
  have hs : 2*√(tail b N i/N)*i < 1 := (lt_div_iff₀ hi').mp (he.symm ▸ hl)
  have hw : work b i ≤ 2*√(work b N/N)*i := by
    simpa [work] using sum_upper b (Nat.zero_le i)
      (fun j hj hj' => flat_cap hb hj (hj'.trans hn))
  have h₀ := work_nonneg hb hn
  have h₁ := work_nonneg hb (le_refl N)
  have h₂ := pow_le_pow_left₀ h₀ hw 2
  have h₃ := pow_le_pow_left₀ (by positivity) hs.le 2
  have ht' : 0 ≤ tail b N i := by linarith
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at h₂ h₃
  field_simp at h₂ h₃
  have h₄ : work b i ^ 2 * tail b N i ≤ work b N := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right h₂ ht',mul_le_mul_of_nonneg_right h₃ h₁]
  by_contra! h
  have h₅ := mul_le_mul_of_nonneg_left ht (show 0 ≤ work b i ^ 2 - 1 by nlinarith)
  have h₆ : work b N = work b i + tail b N i := by unfold tail; ring
  nlinarith

theorem step_sandwich (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) :
    min (1/(i:ℝ)) (2*√((work b N-3)/N)) ≤ b i ∧
    b i ≤ min (1/(i:ℝ)) (2*√(work b N/N)) := by
  refine ⟨?_,le_min (shape_cap hb hi hn) (flat_cap hb hi hn)⟩
  rcases (shape_cap hb hi hn).eq_or_lt with he|hl
  · rw [he]; exact min_le_left _ _
  have hw := prefix_bound hb hi hn hl
  rw [(short_tail hb hi hn hl).2.2.2]
  apply (min_le_right _ _).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (sub_le_sub_left hw _) (by positivity))) (by norm_num)

theorem crude_floor (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) :
    min (1/(i:ℝ)) (√((1:ℝ)/N)) ≤ b i := by
  rcases (shape_cap hb hi hn).eq_or_lt with he|hl
  · rw [he]; exact min_le_left _ _
  obtain ⟨_,_,ht,he⟩ := short_tail hb hi hn hl
  rw [he]
  apply (min_le_right _ _).trans
  apply Real.sqrt_le_iff.mpr
  have ht' : 0 ≤ tail b N i := by linarith
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x/y-1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

/-- A discrete lower integral comparison valid even when no index reaches
the reciprocal branch. -/
theorem harmonic_lower (ha : 0 < a) (hb : ∀ i, 1 ≤ i → i ≤ N → min (1/(i:ℝ)) a ≤ b i) :
    1 + log (((N:ℝ)+1)*a) - a ≤ work b N := by
  induction N with
  | zero => simpa [work] using (show 1+log a-a ≤ 0 by linarith [Real.log_le_sub_one_of_pos ha])
  | succ n ih =>
    let x := (n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    rcases le_total a (1/x) with hl|hl
    · have hw := sum_lower (a:=a) b (Nat.zero_le (n+1)) (by
        intro i hi hi'
        have hc : (i:ℝ) ≤ x := by unfold x; exact_mod_cast hi'
        exact le_trans (le_min (hl.trans (one_div_le_one_div_of_le (index_pos hi) hc)) le_rfl)
          (hb i hi hi'))
      rw [show work b 0 = 0 by simp [work],sub_zero,Nat.cast_zero,sub_zero] at hw
      push_cast at hw ⊢
      linarith [Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)*a by positivity)]
    have h₁ := hb (n+1) (by omega) le_rfl
    rw [work_succ]
    push_cast at h₁ ⊢
    rw [min_eq_left hl] at h₁
    have h₂ := log_increment (show 0 < (x+1)*a by positivity) (mul_pos hx ha)
    rw [mul_div_mul_right _ _ ha.ne',add_div,div_self hx.ne'] at h₂
    specialize ih (fun i hi hi' => hb i hi (by omega))
    unfold x at *
    linarith

theorem harmonic_upper (ha : 0 < a) (hb : ∀ i, 1 ≤ i → i ≤ N → b i ≤ min (1/(i:ℝ)) a)
    (hN : 1 ≤ (N:ℝ)*a) : work b N ≤ 1 + log ((N:ℝ)*a) := by
  induction N with
  | zero => norm_num at hN
  | succ n ih =>
    let x := (n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have h₁ := (le_min_iff.mp (hb (n+1) (by omega) le_rfl)).1
    push_cast at h₁ hN ⊢
    rw [work_succ]
    by_cases hh : 1 ≤ (n:ℝ)*a
    · specialize ih (fun i hi hi' => hb i hi (by omega)) hh
      have h₂ := log_increment (zero_lt_one.trans_le hh) (mul_pos hx ha)
      rw [mul_div_mul_right _ _ ha.ne',show (n:ℝ)/x = 1-1/x by unfold x; field_simp; ring] at h₂
      unfold x at h₂
      linarith
    have hw := sum_upper (a:=a) b (Nat.zero_le n)
      (fun i hi hi' => (le_min_iff.mp (hb i hi (by omega))).2)
    rw [show work b 0 = 0 by simp [work],sub_zero,Nat.cast_zero,sub_zero] at hw
    have h₂ := log_increment zero_lt_one (mul_pos hx ha)
    rw [Real.log_one] at h₂
    have h₃ : (n:ℝ)*a+1/x ≤ 2-1/(x*a) := by
      have h₄ : 0 ≤ (1-n*a)*(x*a-1) := mul_nonneg (by linarith) (sub_nonneg.mpr hN)
      field_simp
      unfold x at *
      linarith
    unfold x at *
    linarith

def halfLog (N : ℕ) := log N / 2

theorem log_work (ha : 0 < a) (hn : 1 ≤ N) :
    log (N * (2*√(a/N))) = log 2 + halfLog N + log a / 2 := by
  have hp := index_pos hn
  unfold halfLog
  rw [Real.log_mul hp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt (by positivity),Real.log_div ha.ne' hp.ne']
  ring

theorem mass_floor (hb : Shape N b) (hn : 1 ≤ N) : halfLog N ≤ work b N := by
  have hp := index_pos hn
  have hw := harmonic_lower (a:=√((1:ℝ)/N)) (by positivity)
    (fun i hi hi' => crude_floor hb hi hi')
  have h₁ := Real.log_le_log (show 0 < (N:ℝ) by positivity)
    (show (N:ℝ) ≤ N+1 by linarith)
  have h₂ : √((1:ℝ)/N) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      rw [one_pow,div_le_one hp]
      exact_mod_cast hn⟩
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_div one_ne_zero hp.ne',Real.log_one] at hw
  unfold halfLog
  linarith

theorem mass_upper (hb : Shape N b) (hn : 1 ≤ N) :
    work b N ≤ 1 + log 2 + halfLog N + log (work b N) / 2 := by
  have hp := index_pos hn
  have hs := root_positive hb hn
  have h₁ : 1 ≤ (N:ℝ)*(2*√(work b N/N)) := by
    rw [mul_comm,← div_le_iff₀ hp]
    linarith [root_floor hn (work_floor hb hn)]
  have hw := harmonic_upper (a:=2*√(work b N/N)) (by positivity)
    (fun i hi hi' => (step_sandwich hb hi hi').2) h₁
  rw [log_work ((one_div_pos.mpr hp).trans_le (work_floor hb hn)) hn] at hw
  linarith

def prediction (N : ℕ) := halfLog N + 1 + log 2 + log (halfLog N)/2

theorem prediction_upper (hb : Shape N b) (hn : 1 ≤ N) (hl : 3 < halfLog N) :
    work b N - prediction N ≤ (1+log 2 + log (halfLog N)/2)/(2*halfLog N - 1) := by
  have h₁ := mass_upper hb hn
  have h₂ : 0 < halfLog N := by linarith
  have h₃ := log_increment (h₂.trans_le (mass_floor hb hn)) h₂
  have h₄ := mul_le_mul_of_nonneg_right h₃ h₂.le
  rw [sub_mul (work b N/halfLog N),div_mul_cancel₀ _ h₂.ne'] at h₄
  rw [le_div_iff₀ (by linarith : 0 < 2*halfLog N - 1)]
  unfold prediction
  linarith [mul_le_mul_of_nonneg_right h₁ h₂.le]

theorem prediction_lower (hb : Shape N b) (hn : 1 ≤ N) (hl : 3 < halfLog N) :
    prediction N - work b N ≤ 3/(2*(halfLog N-3)) + 2*√((halfLog N-3)/N) := by
  have hp := index_pos hn
  have hh : 0 < halfLog N - 3 := by linarith
  let x := 2*√((halfLog N-3)/N)
  have hx : 0 < x := by unfold x; positivity
  have hw : ∀ i, 1 ≤ i → i ≤ N → min (1/(i:ℝ)) x ≤ b i := by
    intro i hi hi'
    apply le_trans _ (step_sandwich hb hi hi').1
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (sub_le_sub_right (mass_floor hb hn) _) hp.le)) (by norm_num))
  have h₁ := harmonic_lower hx hw
  have h₂ := Real.log_le_log (mul_pos hp hx) (mul_le_mul_of_nonneg_right
    (show (N:ℝ) ≤ N+1 by linarith) hx.le)
  unfold x at *
  rw [log_work hh hn] at h₂
  have h₃ := log_increment (show 0 < halfLog N by linarith) hh
  have h₄ : (halfLog N/(halfLog N-3)-1)/2 = 3/(2*(halfLog N-3)) := by field_simp; ring
  unfold prediction
  linarith

theorem three_terms (hb : Shape N b) (hn : 1 ≤ N) (hl : 3 < halfLog N) :
    -(3/(2*(halfLog N-3)) + 2*√((halfLog N-3)/N)) ≤ work b N - prediction N ∧
    work b N - prediction N ≤ (1+log 2 + log (halfLog N)/2)/(2*halfLog N - 1) :=
  ⟨by linarith [prediction_lower hb hn hl],prediction_upper hb hn hl⟩

end Last
