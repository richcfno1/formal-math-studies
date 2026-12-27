import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Function

/-! Projected subgradient traces, normalized to unit Lipschitz constant and a
minimizer of value zero at the origin. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}

structure Instance where
  f : ℝ → ℝ
  g : ℝ → ℝ
  S : Set ℝ
  proj : ℝ → ℝ
  closed : IsClosed S
  convex : Convex ℝ S
  inside : ∀ y, proj y ∈ S
  variational : ∀ y, ∀ z ∈ S, (proj y - y) * (proj y - z) ≤ 0
  opt : 0 ∈ S
  value : f 0 = 0
  minimum : ∀ x ∈ S, 0 ≤ f x
  support : ∀ x y, f x + g x * (y-x) ≤ f y
  bound : ∀ x, |g x| ≤ 1

def Steps (h : ℕ → ℝ) (n : ℕ) := ∀ i, 1 ≤ i → i ≤ n → 0 ≤ h i

def work (h : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, h (i+1)

def run (P : Instance) (h : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => P.proj (run P h a n - h (n+1) * P.g (run P h a n))

def Cap (h : ℕ → ℝ) (R : ℝ) (n : ℕ) (r : ℝ) :=
  ∀ P : Instance, ∀ a ∈ P.S, |a| ≤ R → P.f (run P h a n) ≤ r

def Tests (h : ℕ → ℝ) (R : ℝ) (n : ℕ) (r : ℝ) :=
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (R - u * work h n) ≤ r) ∧
  ∀ i, 1 ≤ i → i ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    u * (h i - u * (work h n - work h i)) ≤ r

theorem work_succ (h : ℕ → ℝ) (n : ℕ) : work h (n+1) = work h n + h (n+1) := sum_range_succ _ _

theorem convex_objective (P : Instance) : ConvexOn ℝ Set.univ P.f := by
  refine ⟨convex_univ,fun x _ y _ α β ha hb h => ?_⟩
  simp only [smul_eq_mul]
  let z := α*x + β*y
  change P.f z ≤ _
  linear_combination α * P.support z x + β * P.support z y +
    (P.g z * z - P.f z) * h

theorem difference (P : Instance) (x y : ℝ) : P.f x - P.f y ≤ |x-y| := by
  calc
    _ ≤ P.g x * (x-y) := by linarith [P.support x y]
    _ ≤ |P.g x * (x-y)| := le_abs_self _
    _ ≤ |x-y| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (P.bound _)

theorem lipschitz (P : Instance) (x y : ℝ) : |P.f x - P.f y| ≤ |x-y| := by
  have hd := difference P y x
  rw [abs_sub_comm] at hd
  exact abs_le.mpr ⟨by linarith,difference P x y⟩

theorem feasible (P : Instance) (ha : a ∈ P.S) (h : ℕ → ℝ) (n : ℕ) :
    run P h a n ∈ P.S := by
  cases n with
  | zero => exact ha
  | succ n => exact P.inside _

/-- Either the last step crossed zero or the terminal secant slope controls
the previous distance and remains a lower bound on the previous secant. -/
theorem retreat (P : Instance) {x y η : ℝ} (hx : x ∈ P.S) (hy : y = P.proj (x - η * P.g x))
    (hh : 0 ≤ η) (ht : u * |y| ≤ P.f y) :
    |y| ≤ η ∨ (|y| + η*u ≤ |x| ∧ u * |x| ≤ P.f x) := by
  have hp := P.variational (x - η * P.g x) 0 P.opt
  rw [← hy,sub_zero] at hp
  have hg := P.support x 0
  have hu := P.support y 0
  have hf := P.minimum x hx
  rw [P.value] at hg hu
  have hl := P.support y x
  by_cases h : |y| ≤ η
  · exact .inl h
  right
  push Not at h
  rcases le_total 0 y with hy'|hy'
  · rw [abs_of_nonneg hy'] at h ht ⊢
    have h₁ := nonpos_of_mul_nonpos_left hp (hh.trans_lt h)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (P.bound x)).1 hh
    have hx' : 0 < x := by linarith
    rw [abs_of_pos hx']
    have gp : 0 ≤ P.g x := nonneg_of_mul_nonneg_left (by linarith) hx'
    have hd : y ≤ x := by linarith [mul_nonneg hh gp]
    have hgy : u ≤ P.g y := le_of_mul_le_mul_right (by linarith) (hh.trans_lt h)
    have fx : u*x ≤ P.f x := by linarith [mul_le_mul_of_nonneg_left hgy (sub_nonneg.mpr hd)]
    have gx : u ≤ P.g x := le_of_mul_le_mul_right (by linarith) hx'
    exact ⟨by linarith [mul_le_mul_of_nonneg_left gx hh],fx⟩
  rw [abs_of_nonpos hy'] at h ht ⊢
  have h₁ : 0 ≤ y - (x - η * P.g x) :=
    nonneg_of_mul_nonpos_left hp (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (P.bound x)).2 hh
  have hx' : x < 0 := by linarith
  rw [abs_of_neg hx']
  have gp : P.g x ≤ 0 := nonpos_of_mul_nonneg_left (by linarith) hx'
  have hd : x ≤ y := by linarith [mul_nonpos_of_nonneg_of_nonpos hh gp]
  have hgy : u ≤ -P.g y := le_of_mul_le_mul_right (by linarith) (show 0 < -y by linarith)
  have fx : u*(-x) ≤ P.f x := by linarith [mul_le_mul_of_nonneg_left hgy (sub_nonneg.mpr hd)]
  have gx : u ≤ -P.g x := le_of_mul_le_mul_right (by linarith) (neg_pos.mpr hx')
  exact ⟨by linarith [mul_le_mul_of_nonneg_left gx hh],fx⟩

theorem source (P : Instance) (ha : a ∈ P.S) (hr : |a| ≤ R) (hs : Steps h n)
    (ht : u * |run P h a n| ≤ P.f (run P h a n)) :
    |run P h a n| ≤ R - u * work h n ∨
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ |run P h a n| ≤ h i - u * (work h n - work h i) := by
  induction n with
  | zero => exact .inl (by simpa [run,work] using hr)
  | succ n ih =>
    rcases retreat P (feasible P ha h n) (y:=run P h a (n+1))
      (by rw [run]) (hs (n+1) (by omega) le_rfl) ht with hc | ⟨hx,ht'⟩
    · exact .inr ⟨n+1,by omega,le_rfl,by simpa using hc⟩
    rcases ih (fun i hi hn => hs i hi (by omega)) ht' with h₀ | ⟨i,hi,hn,h₀⟩
    · left
      rw [work_succ]
      linarith
    right
    refine ⟨i,hi,by omega,?_⟩
    rw [work_succ]
    linarith

theorem upper (hs : Steps h n) (ht : Tests h R n r) : Cap h R n r := by
  intro P a ha hr
  let y := run P h a n
  have hy := feasible P ha h n
  change P.f y ≤ r
  by_cases he : y = 0
  · rw [he,P.value]
    simpa using ht.1 0 le_rfl zero_le_one
  let v := P.f y / |y|
  have hp := abs_pos.mpr he
  have hv : 0 ≤ v := div_nonneg (P.minimum _ hy) hp.le
  have hv' : v ≤ 1 := (div_le_iff₀ hp).mpr (by simpa [P.value] using difference P y 0)
  have hv₀ : v * |y| = P.f y := div_mul_cancel₀ _ hp.ne'
  rw [← hv₀]
  rcases source P ha hr hs hv₀.le with h₀ | ⟨i,hi,hn,h₀⟩
  · exact (mul_le_mul_of_nonneg_left h₀ hv).trans (ht.1 v hv hv')
  exact (mul_le_mul_of_nonneg_left h₀ hv).trans (ht.2 i hi hn v hv hv')

end Last
