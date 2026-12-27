import Shape
import Witness

/-! Exact feasibility, domination and stability at a prescribed deadline. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}

def Anytime (h : ℕ → ℝ) (R : ℝ) (N : ℕ) (C : ℝ) :=
  Steps h N ∧ ∀ t, 1 ≤ t → t ≤ N → Cap h R t (C/t)

theorem at_time (ha : Anytime h R N C) (hR : 0 < R) (ht : 1 ≤ t) (hn : t ≤ N) :
    Tests h R t (C/t) :=
  necessity (fun j hj hj' => ha.1 j hj (hj'.trans hn)) hR (ha.2 t ht hn)

theorem scaling (b : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    work (fun i => C*b i) n = C * work b n := by simp [work,mul_sum]

theorem budget (ha : Anytime h R N C) (hR : 0 < R) (hn : 1 ≤ N) : 0 ≤ C := by
  simpa using (at_time ha hR le_rfl hn).1 0 le_rfl zero_le_one

theorem work_floor (hb : Shape N b) (hn : 1 ≤ N) : 1/(N:ℝ) ≤ work b N := by
  have hw := tail_floor hb (i:=0) hn
  simpa [tail,work] using hw

theorem root_positive (hb : Shape N b) (hn : 1 ≤ N) : 0 < √(work b N/N) := by
  have hp := index_pos hn
  have hw := (one_div_pos.mpr hp).trans_le (work_floor hb hn)
  positivity

theorem square_test (ht : 1 ≤ t) (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hr : R ≤ 2*C*a) (hw : a^2*t ≤ r) :
    u*(R-u*(C*r)) ≤ C/t := by
  have hp := index_pos ht
  apply (le_div_iff₀ hp).mpr
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hu) hp.le
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ C*u^2*t by positivity)
  linarith [mul_nonneg hc (sq_nonneg (a*u*t-1))]

theorem design (hb : Shape N b) (hn : 1 ≤ N) (hc : 0 ≤ C) (hr : R ≤ 2*C*√(work b N/N)) :
    Anytime (fun i => C*b i) R N C := by
  have hs : Steps (fun i => C*b i) N :=
    fun i hi hi' => mul_nonneg hc (step_positive hb hi hi').le
  refine ⟨hs,fun t ht ht' => upper (fun j hj hj' => hs j hj (hj'.trans ht')) ?_⟩
  constructor
  · intro u hu _
    rw [scaling]
    apply square_test ht hc hu hr
    rw [Real.sq_sqrt (Real.sqrt_pos.mp (root_positive hb hn)).le]
    exact average_lower hb ht ht'
  intro i hi hit u hu hu'
  rw [scaling,scaling,← mul_sub]
  rcases hit.eq_or_lt with rfl|h
  · rw [sub_self,mul_zero,mul_zero,sub_zero]
    apply (mul_le_of_le_one_left (hs i hi ht') hu').trans
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (shape_cap hb hi ht') hc
  apply square_test (a:=b i/2) ht hc hu (by linarith)
  rw [div_pow,show (2:ℝ)^2=4 by norm_num]
  exact cross_chord hb hi h ht'

/-- Test at an interior slope determined by a target suffix. Keeping the
actual suffix here gives a deficit, with no estimate on the sign required. -/
theorem price (hn : 1 ≤ N) (ha : 1/(N:ℝ) ≤ a)
    (hw : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (R-u*r) ≤ C/N) :
    R + (C*a-r)/(N*√(a/N)) ≤ 2*C*√(a/N) := by
  have hp := index_pos hn
  have hq := (one_div_pos.mpr hp).trans_le ha
  let z := √(a/N)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : 1 ≤ (N:ℝ)*z := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (root_floor hn ha)
  have h₂ := hw (1/(N*z)) (by positivity) ((div_le_one (by positivity)).mpr h₁)
  have h₃ : z^2*N = a := by
    unfold z
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  change R + (C*a-r)/(N*z) ≤ 2*C*z
  field_simp at h₂ ⊢
  linarith [congrArg (fun x => C*x) h₃]

theorem step_ceiling (ha : Anytime h R N C) (hR : 0 < R) (hi : 1 ≤ i) (hn : i ≤ N) :
    h i ≤ C/i := by
  simpa using (at_time ha hR hi hn).2 i hi le_rfl 1 zero_le_one le_rfl

theorem step_dominance (hb : Shape N b) (ha : Anytime h R N C)
    (hR : 0 < R) (hi : 1 ≤ i) (hn : i ≤ N) :
    h i ≤ C*b i ∧ tail h N i ≤ C*tail b N i := by
  have hp := hi.trans hn
  have hc := budget ha hR hp
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [hb.1,tail_end,tail_end,mul_zero,← mul_div_assoc,mul_one]
    exact ⟨step_ceiling ha hR hi le_rfl,le_rfl⟩
  | of_succ i hn ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hw : tail h N i ≤ C*tail b N i := by
      rw [tail_step,tail_step b N i]
      linarith
    refine ⟨?_,hw⟩
    have ht := price (R:=h i) (r:=tail h N i) hp (tail_floor hb hn)
      ((at_time ha hR hp le_rfl).2 i hi hn.le)
    have hl := div_nonneg (sub_nonneg.mpr hw) (show 0 ≤ (N:ℝ)*√(tail b N i/N) by positivity)
    rw [hb.2 i hi hn]
    rcases le_total (1/(i:ℝ)) (2*√(tail b N i/N)) with h'|h'
    · rw [min_eq_left h',← mul_div_assoc,mul_one]
      exact step_ceiling ha hR hi hn.le
    rw [min_eq_right h']
    linarith

theorem total_dominance (hb : Shape N b) (ha : Anytime h R N C) (hR : 0 < R) :
    work h N ≤ C*work b N := by
  rw [← scaling]
  exact sum_le_sum fun i hi => (step_dominance hb ha hR (i:=i+1) (by omega) (mem_range.mp hi)).1

theorem deficit (hb : Shape N b) (ha : Anytime h R N C) (hR : 0 < R) (hn : 1 ≤ N) :
    R + (C*work b N-work h N)/(N*√(work b N/N)) ≤ 2*C*√(work b N/N) :=
  price hn (work_floor hb hn) (at_time ha hR hn le_rfl).1

theorem necessary_budget (hb : Shape N b) (ha : Anytime h R N C)
    (hR : 0 < R) (hn : 1 ≤ N) : R ≤ 2*C*√(work b N/N) := by
  have hw := div_nonneg (sub_nonneg.mpr (total_dominance hb ha hR))
    (show 0 ≤ (N:ℝ)*√(work b N/N) by positivity)
  linarith [deficit hb ha hR hn]

def best (N : ℕ) (R : ℝ) := R / (2*√(work (grid N) N/N))

theorem optimum_eq (hn : 1 ≤ N) (R : ℝ) : R = 2*best N R*√(work (grid N) N/N) := by
  have hp := root_positive (grid_shape N) hn
  unfold best
  field_simp

theorem optimal_grid (hn : 1 ≤ N) (hR : 0 < R) :
    Anytime (fun i => best N R*grid N i) R N (best N R) := by
  apply design (grid_shape N) hn _ (optimum_eq hn R).le
  unfold best
  positivity

theorem attainable (hn : 1 ≤ N) (hR : 0 < R) :
    (∃ h, Anytime h R N C) ↔ best N R ≤ C := by
  have hp := root_positive (grid_shape N) hn
  unfold best
  rw [div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨h,ha⟩
    linarith [necessary_budget (grid_shape N) ha hR hn]
  intro he
  have hc := nonneg_of_mul_nonneg_left (hR.le.trans he) (by positivity)
  exact ⟨_,design (grid_shape N) hn hc (by linarith)⟩

theorem stability (hn : 1 ≤ N) (hR : 0 < R) (ha : Anytime h R N C) :
    ∑ j ∈ range N, |C*grid N (j+1)-h (j+1)| ≤
      2*(C-best N R)*work (grid N) N := by
  calc
    _ = work (fun i => C*grid N i) N - work h N := by
      unfold work
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j hj => abs_of_nonneg
        (sub_nonneg.mpr (step_dominance (grid_shape N) ha hR (i:=j+1) (by omega) (mem_range.mp hj)).1)
    _ ≤ _ := ?_
  have hp := root_positive (grid_shape N) hn
  have hp' := index_pos hn
  let z := √(work (grid N) N/N)
  have hz : z^2*N = work (grid N) N := by
    unfold z
    rw [Real.sq_sqrt (Real.sqrt_pos.mp hp).le,div_mul_cancel₀ _ hp'.ne']
  have hd := deficit (grid_shape N) ha hR hn
  have hw := (div_le_iff₀ (mul_pos hp' hp)).mp (le_sub_left_of_add_le hd)
  rw [scaling]
  have he : R*N*z = 2*best N R*work (grid N) N := by
    calc
      _ = (2*best N R*z)*N*z := by
        exact congrArg (fun x => x*N*z) (optimum_eq hn R)
      _ = _ := by linear_combination 2*best N R * hz
  linarith [congrArg (fun x => C*x) hz]

theorem rigidity (hn : 1 ≤ N) (hR : 0 < R) (ha : Anytime h R N (best N R))
    (hi : 1 ≤ i) (hi' : i ≤ N) : h i = best N R*grid N i := by
  have hd := stability hn hR ha
  rw [sub_self,mul_zero,zero_mul] at hd
  cases i with
  | zero => omega
  | succ i =>
    have h₀ := single_le_sum (s:=range N) (f:=fun j => |best N R*grid N (j+1)-h (j+1)|)
      (fun j _ => abs_nonneg _) (mem_range.mpr (show i < N by omega))
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp (h₀.trans hd))).symm

end Last
