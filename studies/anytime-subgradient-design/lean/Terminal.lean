import Design

/-! Imposing the cap at the terminal time alone. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}

theorem price_one (ha : 1 ≤ a) (hw : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (R-u*r) ≤ C) :
    R + (C*a-r)/√a ≤ 2*C*√a := by
  simpa using price (N:=1) (R:=R) (r:=r) (a:=a) (C:=C)
    le_rfl (by simpa using ha) (by simpa using hw)

theorem square_one (ha : 0 ≤ a) (hc : 0 ≤ C) (hu : 0 ≤ u) (hr : R ≤ 2*C*√a) :
    u*(R-u*(C*a)) ≤ C := by
  simpa using square_test (r:=a) (t:=1) le_rfl hc hu hr (by simp [Real.sq_sqrt ha])

theorem work_constant (a : ℝ) (n : ℕ) : work (fun _ => a) n = n*a := by simp [work]

theorem constant_exact (hR : 0 < R) (ha : 0 ≤ a) (hn : 1 ≤ N) :
    Cap (fun _ => a) R N r ↔
      a ≤ r ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (R-u*(N*a)) ≤ r := by
  rw [exact_cap (fun _ _ _ => ha) hR]
  constructor
  · intro ht
    exact ⟨by simpa using ht.2 N hn le_rfl 1 zero_le_one le_rfl,
      by simpa only [work_constant] using ht.1⟩
  rintro ⟨hl,hw⟩
  refine ⟨by simpa only [work_constant] using hw,?_⟩
  intro i _ hi u hu hu'
  rw [work_constant,work_constant]
  have hd := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi) ha
  linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hd),mul_le_of_le_one_left ha hu']

theorem tight_constant (hR : 0 < R) (ha : 0 ≤ a) (hn : 1 ≤ N)
    (hc : Cap (fun _ => a) R N r) :
    R/(2*√N) ≤ r ∧ (r = R/(2*√N) → a = r) := by
  have hp := index_pos hn
  have hs : 0 < √(N:ℝ) := by positivity
  obtain ⟨hl,hw⟩ := (constant_exact hR ha hn).mp hc
  have hd := price_one (by exact_mod_cast hn : (1:ℝ) ≤ N) hw
  have hn' := mul_le_mul_of_nonneg_left hl hp.le
  have hh := div_nonneg (show 0 ≤ r*N-N*a by linarith) hs.le
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  intro he
  have he' := (eq_div_iff (by positivity)).mp he
  have hz : r*N-N*a ≤ 0 := by
    have h₀ : (r*N-N*a)/√(N:ℝ) ≤ 0 := by linarith
    simpa using (div_le_iff₀ hs).mp h₀
  exact le_antisymm hl (le_of_mul_le_mul_left (by linarith) hp)

theorem best_constant (hR : 0 < R) (hn : 1 ≤ N) :
    (∃ a, 0 < a ∧ Cap (fun _ => a) R N r) ↔ R/(2*√N) ≤ r := by
  constructor
  · rintro ⟨a,ha,hc⟩
    exact (tight_constant hR ha.le hn hc).1
  intro hl
  have hp := index_pos hn
  let a := R/(2*√N)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,(constant_exact hR ha.le hn).mpr ⟨hl,?_⟩⟩
  intro u hu _
  rw [mul_comm (N:ℝ)]
  apply le_trans _ hl
  exact square_one hp.le ha.le hu (by unfold a; field_simp; exact le_rfl)

/-- The first component gives the next step going backwards from the
endpoint, the second gives cumulative work after adding the step. -/
def finalPrep : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | m+1 =>
    let q := finalPrep m
    (2*√q.2, q.2 + 2*√q.2)

def finalGrid (N i : ℕ) := (finalPrep (N-i)).1

theorem final_tail (m : ℕ) (hm : m < N) :
    tail (finalGrid N) N (N-m-1) = (finalPrep m).2 := by
  induction m with
  | zero =>
    rw [tail_step,show N-0-1+1=N by omega,tail_end,add_zero,finalGrid,Nat.sub_self,finalPrep]
  | succ m ih =>
    rw [tail_step,show N-(m+1)-1+1=N-m-1 by omega,ih (by omega),finalGrid,
      show N-(N-m-1)=m+1 by omega,finalPrep,add_comm]

theorem final_step (hi : 1 ≤ i) (hn : i < N) :
    finalGrid N i = 2*√(tail (finalGrid N) N i) := by
  have hw := final_tail (N-i-1) (show N-i-1 < N by omega)
  rw [show N-(N-i-1)-1=i by omega] at hw
  rw [finalGrid,hw,show N-i=N-i-1+1 by omega,finalPrep,Nat.add_sub_cancel]

theorem final_end (N : ℕ) : finalGrid N N = 1 := by rw [finalGrid,Nat.sub_self,finalPrep]

theorem final_floor (hn : i < N) : 1 ≤ tail (finalGrid N) N i := by
  have h : ∀ m : ℕ, 1 ≤ (finalPrep m).2 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [finalPrep]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
  have hw := final_tail (N-i-1) (show N-i-1 < N by omega)
  rw [show N-(N-i-1)-1=i by omega] at hw
  rw [hw]
  exact h _

theorem final_total (hn : 1 ≤ N) : 1 ≤ work (finalGrid N) N := by
  simpa [tail,work] using final_floor (i:=0) hn

theorem final_design (hn : 1 ≤ N) (hc : 0 ≤ C) (hr : R ≤ 2*C*√(work (finalGrid N) N)) :
    Steps (fun i => C*finalGrid N i) N ∧ Cap (fun i => C*finalGrid N i) R N C := by
  have hs : Steps (fun i => C*finalGrid N i) N := by
    intro i hi hi'
    dsimp only
    rcases hi'.eq_or_lt with rfl | h
    · rwa [final_end,mul_one]
    rw [final_step hi h]
    positivity
  refine ⟨hs,upper hs ⟨?_,?_⟩⟩
  · intro u hu _
    rw [scaling]
    exact square_one (zero_le_one.trans (final_total hn)) hc hu hr
  intro i hi hi' u hu hu'
  rw [scaling,scaling,← mul_sub]
  dsimp only
  rcases hi'.eq_or_lt with rfl|h
  · rw [final_end,sub_self,mul_zero,mul_zero,sub_zero,mul_one]
    exact mul_le_of_le_one_left hc hu'
  rw [final_step hi h]
  exact square_one (zero_le_one.trans (final_floor h)) hc hu (by unfold tail; linarith)

theorem final_dominance (hR : 0 < R) (hs : Steps h N) (hc : Cap h R N C)
    (hi : 1 ≤ i) (hn : i ≤ N) :
    h i ≤ C*finalGrid N i ∧ tail h N i ≤ C*tail (finalGrid N) N i := by
  have ht := necessity hs hR hc
  have hp := hi.trans hn
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [final_end,tail_end,tail_end,mul_zero,mul_one]
    exact ⟨by simpa using ht.2 _ hi le_rfl 1 zero_le_one le_rfl,le_rfl⟩
  | of_succ i hn ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hw : tail h N i ≤ C*tail (finalGrid N) N i := by
      rw [tail_step,tail_step (finalGrid N) N i]
      linarith
    refine ⟨?_,hw⟩
    rw [final_step hi hn]
    have hd := price_one (R:=h i) (r:=tail h N i) (final_floor hn) (ht.2 i hi hn.le)
    linarith [div_nonneg (sub_nonneg.mpr hw) (Real.sqrt_nonneg (tail (finalGrid N) N i))]

def finalBest (N : ℕ) (R : ℝ) := R/(2*√(work (finalGrid N) N))

theorem final_stability (hR : 0 < R) (hs : Steps h N) (hc : Cap h R N C) (hn : 1 ≤ N) :
    R + (C*work (finalGrid N) N-work h N)/√(work (finalGrid N) N) ≤ 2*C*√(work (finalGrid N) N) ∧
      work h N ≤ C*work (finalGrid N) N := by
  refine ⟨price_one (final_total hn) (necessity hs hR hc).1,?_⟩
  rw [← scaling]
  exact sum_le_sum fun i hi => (final_dominance hR hs hc (i:=i+1) (by omega) (mem_range.mp hi)).1

theorem final_attainable (hn : 1 ≤ N) (hR : 0 < R) :
    (∃ h, Steps h N ∧ Cap h R N C) ↔ finalBest N R ≤ C := by
  have hp := zero_lt_one.trans_le (final_total hn)
  unfold finalBest
  rw [div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨h,hs,hc⟩
    obtain ⟨h₁,h₂⟩ := final_stability hR hs hc hn
    linarith [div_nonneg (sub_nonneg.mpr h₂) (Real.sqrt_nonneg (work (finalGrid N) N))]
  intro he
  have hc := nonneg_of_mul_nonneg_left (hR.le.trans he) (by positivity)
  exact ⟨_,final_design hn hc (by linarith)⟩

theorem final_rigidity (hn : 1 ≤ N) (hR : 0 < R) (hs : Steps h N)
    (hc : Cap h R N (finalBest N R)) (hi : 1 ≤ i) (hi' : i ≤ N) :
    h i = finalBest N R*finalGrid N i := by
  let C := finalBest N R
  let W := work (finalGrid N) N
  have hp : 0 < W := zero_lt_one.trans_le (final_total hn)
  obtain ⟨h₁,h₂⟩ := final_stability hR hs hc hn
  have he : R = 2*C*√W := by change R = 2*(R/(2*√W))*√W; field_simp
  have hd : (C*W-work h N)/√W ≤ 0 := by linarith
  have hw : work h N = work (fun i => C*finalGrid N i) N := by
    rw [scaling]
    exact le_antisymm h₂ (by linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp hd])
  have h₃ := (sum_eq_sum_iff_of_le (s:=range N) (f:=fun j => h (j+1))
    (g:=fun j => C*finalGrid N (j+1)) (fun j hj =>
      (final_dominance hR hs hc (i:=j+1) (by omega) (mem_range.mp hj)).1)).mp hw
  cases i with
  | zero => omega
  | succ i => exact h₃ i (mem_range.mpr hi')

end Last
