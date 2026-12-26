import Scale

/-! The least number of layers has a sharp logarithmic leading term. -/
noncomputable section
namespace Layer
variable {a b t : ℝ} {L R l : List ℝ} {n : ℕ}

theorem cumulative (ht : 0 < t) (ht' : t ≤ 1/4)
    (h : Best t n (L ++ a::R)) (h0 : t/2 ≤ L.sum+a) :
    |Real.log (L.sum+a) + (R.length:ℝ) * Real.log (1+s)| ≤ potential t L.sum a := by
  induction R generalizing L a with
  | nil =>
    have hm : L.sum+a=1 := by simpa using h.legal.2
    simp only [potential,hm,Real.log_one,List.length_nil,Nat.cast_zero,zero_mul,add_zero,
      abs_zero,div_one]
    positivity
  | cons b R ih =>
    obtain ⟨hx,hy,hm⟩ := neighbors h
    have p := local_pair h
    have hp := step_potential ht ht' hx hy hm p h0
    have hh := ih (L := L ++ [a]) (a := b) (by simpa using h) (by
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      linarith [p.pb])
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hh
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [abs_le] at hh ⊢
    constructor <;> linarith [le_abs_self
      (Real.log (L.sum+a+b) - Real.log (L.sum+a) - Real.log (1+s)),
      neg_le_abs (Real.log (L.sum+a+b) - Real.log (L.sum+a) - Real.log (1+s))]

theorem seed_upper (ht : 0 < t) (ht' : t ≤ 1)
    (h : Minimal t (a::b::R)) : a+b ≤ 10*t := by
  have h0 := budget_free h
  have p := local_pair (L := []) h0
  have hi := first_bound ht.le h
  obtain ⟨_,hr,hm⟩ := neighbors (L := []) h0
  simp only [List.sum_nil,List.sum_cons,zero_add] at hm hi
  have hh := step_bound p ht' ht.le (by
    simp only [cut,List.sum_nil,zero_add]
    exact mul_nonneg zero_le_two (mul_nonneg ht.le hr))
  simp only [cut,List.sum_nil,zero_add] at hh
  have h1 := p.pa
  have h2 := p.pb
  linarith [mul_le_of_le_one_right ht.le (show b+R.sum ≤ 1 by linarith),
    mul_le_of_le_one_right ht.le (show R.sum ≤ 1 by linarith)]

theorem seed_log (ht : 0 < t) (hl : t/2 ≤ a) (hu : a ≤ 10*t) :
    |Real.log t-Real.log a| ≤ 9 := by
  have ha : 0 < a := by linarith
  rw [abs_sub_le_iff,← Real.log_div ht.ne' ha.ne',← Real.log_div ha.ne' ht.ne']
  exact ⟨(Real.log_le_sub_one_of_pos (div_pos ht ha)).trans (by
    rw [sub_le_iff_le_add,div_le_iff₀ ha];linarith),
    (Real.log_le_sub_one_of_pos (div_pos ha ht)).trans (by
    rw [sub_le_iff_le_add,div_le_iff₀ ht];linarith)⟩

theorem seed_potential (ha : 0 < a) (hb : 0 < b) (hl : t/2 ≤ a+b) :
    potential t a b ≤ 64 := by
  unfold potential
  rw [div_le_iff₀ (add_pos ha hb)]
  have he : |b-s*a| ≤ 2*(a+b) := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right root_hi ha.le,
      mul_le_mul_of_nonneg_right root_lo ha.le]
  linarith

theorem layer_asymptotic (ht : 0 < t) (ht' : t ≤ 1/4) (h : Minimal t l) :
    |((l.length:ℝ)-2)*Real.log (1+s) - Real.log (1/t)| ≤ 73 := by
  have h0 := budget_free h
  have hl := needs_two ht (by omega) h0
  match l with
  | [] | [_] => simp at hl
  | a::b::R =>
    have h1 : t ≤ 1 := by linarith
    have h2 := seed h1 h0
    have p := local_pair (L := []) h0
    have e := cumulative (L := [a]) (a := b) ht ht' h0 (by simpa using h2)
    simp only [List.sum_cons,List.sum_nil,add_zero] at e
    have he := e.trans (seed_potential p.pa p.pb h2)
    have hv := seed_log ht h2 (seed_upper ht h1 h)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,
      Real.log_div one_ne_zero ht.ne',Real.log_one]
    rw [abs_le] at he hv ⊢
    constructor <;> linarith

theorem count_estimate (ht : 0 < t) (ht' : t ≤ 1/4) (h : Minimal t l) :
    |(l.length:ℝ) - (2 + Real.log (1/t) / Real.log (1+s))| ≤ 73 / Real.log (1+s) := by
  have hp := Real.log_pos (show 1 < 1+s by linarith [root_lo])
  rw [← sub_sub,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    sub_mul,div_mul_cancel₀ _ hp.ne']
  exact layer_asymptotic ht ht' h
end Layer
