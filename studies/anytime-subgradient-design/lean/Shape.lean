import Excursion

/-! Constructing the largest unit-budget step vector backwards. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}

def tail (b : ℕ → ℝ) (N i : ℕ) := work b N - work b i

theorem tail_end (b : ℕ → ℝ) (N : ℕ) : tail b N N = 0 := sub_self _

theorem tail_step (b : ℕ → ℝ) (N i : ℕ) : tail b N i = b (i+1) + tail b N (i+1) := by
  unfold tail
  rw [work_succ]
  ring

def Shape (N : ℕ) (b : ℕ → ℝ) :=
  b N = 1/(N:ℝ) ∧ ∀ i, 1 ≤ i → i < N →
    b i = min (1/(i:ℝ)) (2*√(tail b N i/N))

def prep (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1/(N:ℝ),1/(N:ℝ))
  | m+1 =>
    let q := prep N m
    let v := min (1/((N-(m+1):ℕ):ℝ)) (2*√(q.2/N))
    (v,v+q.2)

def grid (N i : ℕ) := (prep N (N-i)).1

theorem prep_tail (m : ℕ) (hm : m < N) :
    tail (grid N) N (N-m-1) = (prep N m).2 := by
  induction m with
  | zero =>
    rw [tail_step,show N-0-1+1=N by omega,tail_end,add_zero,grid,Nat.sub_self,prep]
  | succ m ih =>
    rw [tail_step,show N-(m+1)-1+1=N-m-1 by omega,ih (by omega),grid,
      show N-(N-m-1)=m+1 by omega,prep]

theorem grid_shape (N : ℕ) : Shape N (grid N) := by
  constructor
  · rw [grid,Nat.sub_self,prep]
  intro i hi hn
  have hw := prep_tail (N-i-1) (show N-i-1 < N by omega)
  rw [show N-(N-i-1)-1=i by omega] at hw
  rw [grid,hw,show N-i=N-i-1+1 by omega,prep,show N-(N-i-1+1)=i by omega,Nat.add_sub_cancel]

theorem index_pos (hi : 1 ≤ i) : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)

theorem root_floor (hn : 1 ≤ N) (ha : 1/(N:ℝ) ≤ a) : 1/(N:ℝ) ≤ √(a/N) := by
  have hp := index_pos hn
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,one_pow,sq,← div_div]
  exact div_le_div_of_nonneg_right ha hp.le

theorem shape_floor (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) :
    1/(N:ℝ) ≤ b i ∧ 0 ≤ tail b N i := by
  have hp := index_pos (hi.trans hn)
  induction hn using Nat.decreasingInduction with
  | self => rw [hb.1,tail_end]; exact ⟨le_rfl,le_rfl⟩
  | of_succ i hn ih =>
    obtain ⟨hl,hr⟩ := ih (by omega)
    have hf : 1/(N:ℝ) ≤ tail b N i := by rw [tail_step]; linarith
    have hr' := root_floor (show 1 ≤ N by omega) hf
    have hs : 0 < 1/(N:ℝ) := by positivity
    rw [hb.2 i hi hn]
    exact ⟨le_min (one_div_le_one_div_of_le (index_pos hi) (by exact_mod_cast hn.le))
      (by linarith),hs.le.trans hf⟩

theorem tail_floor (hb : Shape N b) (hn : i < N) : 1/(N:ℝ) ≤ tail b N i := by
  rw [tail_step]
  obtain ⟨hl,hr⟩ := shape_floor hb (i:=i+1) (by omega) hn
  linarith

theorem step_positive (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) : 0 < b i :=
  (one_div_pos.mpr (index_pos (hi.trans hn))).trans_le (shape_floor hb hi hn).1

theorem shape_cap (hb : Shape N b) (hi : 1 ≤ i) (hn : i ≤ N) : b i ≤ 1/(i:ℝ) := by
  rcases hn.eq_or_lt with rfl | h
  · exact hb.1.le
  rw [hb.2 i hi h]
  exact min_le_left _ _

theorem descending (hb : Shape N b) (hi : 1 ≤ i) (hn : i < N) : b (i+1) ≤ b i := by
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl|h
  · rw [hb.1]
    exact (shape_floor hb hi hn.le).1
  rw [hb.2 i hi hn,hb.2 (i+1) (by omega) h]
  apply min_le_min
  · exact one_div_le_one_div_of_le (index_pos hi) (by exact_mod_cast (Nat.le_succ i))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [tail_step b N i]
  exact le_add_of_nonneg_left (step_positive hb (by omega) hn).le

theorem root_increment (hn : 1 ≤ N) (ha : 1/(N:ℝ) ≤ a) :
    √((2*√(a/N)+a)/N) ≤ 2*√(a/N) := by
  have hp := index_pos hn
  have ha' := (one_div_pos.mpr hp).trans_le ha
  have hw : √(a/N) ≤ a := Real.sqrt_le_iff.mpr ⟨ha'.le,by
    rw [← mul_one_div,sq]
    exact mul_le_mul_of_nonneg_left ha ha'.le⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem next_ratio (hb : Shape N b) (hi : 1 ≤ i) (hn : i < N) : b i ≤ 2*b (i+1) := by
  have hx : 1/(i:ℝ) ≤ 2*(1/((i+1:ℕ):ℝ)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (index_pos hi) (by positivity)]
    push_cast
    linarith [(show (1:ℝ) ≤ i by exact_mod_cast hi)]
  have hx' := (shape_cap hb hi hn.le).trans hx
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl|h
  · rw [hb.1]
    exact hx'
  rw [hb.2 (i+1) (by omega) h]
  rcases le_total (1/((i+1:ℕ):ℝ)) (2*√(tail b N (i+1)/N)) with hl|hl
  · rwa [min_eq_left hl]
  rw [min_eq_right hl,hb.2 i hi hn]
  apply le_trans (min_le_right _ _)
  rw [tail_step b N i,hb.2 (i+1) (by omega) h,min_eq_right hl]
  exact mul_le_mul_of_nonneg_left (root_increment (by omega) (tail_floor hb h)) (by norm_num)

theorem step_order (hb : Shape N b) (hi : 1 ≤ i) (hit : i ≤ t) (ht : t ≤ N) : b t ≤ b i := by
  induction t,hit using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih => exact (descending hb (by omega) ht).trans (ih (by omega))

theorem sum_lower (h : ℕ → ℝ) (hit : i ≤ t)
    (ha : ∀ j, i < j → j ≤ t → a ≤ h j) :
    a*((t:ℝ)-i) ≤ work h t - work h i := by
  induction t,hit using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [work_succ]
    push_cast
    linarith [ih (fun j hj hj' => ha j hj (by omega)),ha (t+1) (by omega) le_rfl]

theorem sum_upper (h : ℕ → ℝ) (hit : i ≤ t)
    (ha : ∀ j, i < j → j ≤ t → h j ≤ a) :
    work h t - work h i ≤ a*((t:ℝ)-i) := by
  induction t,hit using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [work_succ]
    push_cast
    linarith [ih (fun j hj hj' => ha j hj (by omega)),ha (t+1) (by omega) le_rfl]

/-- A linear lower bound on cumulative work propagates between two
endpoints. -/
theorem chord (hb : Shape N b) (ht₀ : 1 ≤ t) (hit : i ≤ t) (ht : t ≤ N)
    (hl : a*i ≤ work b i-r) (hr : a*N ≤ work b N-r) :
    a*t ≤ work b t-r := by
  rcases le_total a (b t) with h|h
  · have h₁ := sum_lower b hit (fun j hj hj' =>
      h.trans (step_order hb (by omega) hj' ht))
    linarith
  have h₁ := sum_upper b ht (fun j hj hj' =>
    (step_order hb ht₀ hj.le hj').trans h)
  linarith

theorem average_lower (hb : Shape N b) (ht₀ : 1 ≤ t) (ht : t ≤ N) :
    (work b N/N)*t ≤ work b t := by
  have hp := index_pos (ht₀.trans ht)
  simpa using chord (a:=work b N/N) (i:=0) (r:=0) hb ht₀ (by omega) ht
    (by simp [work]) (by rw [div_mul_cancel₀ _ hp.ne',sub_zero])

theorem cross_final (hb : Shape N b) (hi : 1 ≤ i) (hn : i < N) :
    (b i)^2/4*N ≤ tail b N i := by
  have hp := index_pos (hi.trans hn.le)
  have hp' := (shape_floor hb hi hn.le).2
  have hw : b i ≤ 2*√(tail b N i/N) := by rw [hb.2 i hi hn]; exact min_le_right _ _
  have hs := pow_le_pow_left₀ (step_positive hb hi hn.le).le hw 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply (le_div_iff₀ hp).mp
  linarith

theorem cross_first (hb : Shape N b) (hi : 1 ≤ i) (hn : i < N) :
    (b i)^2/4*((i+1:ℕ):ℝ) ≤ work b (i+1)-work b i := by
  have h₁ := step_positive hb hi hn.le
  have h₂ := next_ratio hb hi hn
  have h₃ := (le_div_iff₀ (index_pos hi)).mp (shape_cap hb hi hn.le)
  have h₄ : b i * ((i+1:ℕ):ℝ) ≤ 2 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ i by exact_mod_cast hi) h₁.le]
  rw [work_succ]
  linarith [mul_le_mul_of_nonneg_left h₄ h₁.le]

theorem cross_chord (hb : Shape N b) (hi : 1 ≤ i) (hit : i < t) (ht : t ≤ N) :
    (b i)^2/4*t ≤ work b t-work b i :=
  chord hb (by omega) hit ht (cross_first hb hi (by omega)) (cross_final hb hi (by omega))

end Last
