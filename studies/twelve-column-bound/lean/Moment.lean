import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An improved second moment bound for weighted binary column distances. -/

noncomputable section
namespace TwelveColumnBound

variable {I A : Type} [Fintype I] [Fintype A]

def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

theorem avg_const {w : I → ℝ} (hw : ∑ i, w i = 1) (a : ℝ) :
    avg w (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, hw, one_mul]

theorem avg_add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w f g : I → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (w f : I → ℝ) (c : ℝ) :
    avg w (fun i => c * f i) = c * avg w f := by
  simp only [avg, Finset.mul_sum, mul_left_comm c]

theorem avg_swap (w : I → ℝ) (v : A → ℝ) (f : I → A → ℝ) :
    avg w (fun i => avg v (fun a => f i a)) = avg v (fun a => avg w (fun i => f i a)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    mul_left_comm _ _ _

theorem avg_mono {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

def pair (w : I → ℝ) (d : I → I → ℝ) := avg w fun i => avg w (d i)

theorem pair_mono {w : I → ℝ} {f g : I → I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, f i j ≤ g i j) : pair w f ≤ pair w g :=
  avg_mono hw fun i => avg_mono hw (h i)

def far (x : ℝ) : ℝ := if 1 / 3 < x then 1 else 0

theorem far_adjacent {x y z : ℝ} (h : x + y + z ≤ 1) :
    far x * (far y + far z) ≤ far x := by
  unfold far
  split_ifs <;> linarith

theorem pair_far {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : I → I → ℝ) (symm : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j + d i k + d j k ≤ 1) :
    pair w (fun i j => far (d i j)) ≤ 1 / 2 := by
  let e := fun i j => far (d i j)
  let u := fun i => avg w (e i)
  have edge : ∀ i j, e i j * (u i + u j) ≤ e i j := by
    intro i j
    have h := avg_mono (w := w) (f := fun k => e i j * (e i k + e j k))
      (g := fun _ => e i j) hw fun k => far_adjacent (tri i j k)
    rwa [avg_scale, avg_add, avg_const hs] at h
  have hh := pair_mono (w := w) (f := fun i j => e i j * (u i + u j)) (g := e) hw edge
  have left : pair w (fun i j => e i j * u i) = avg w (fun i => u i ^ 2) := by
    unfold pair
    apply congrArg (avg w)
    funext i
    simp only [mul_comm _ (u i), avg_scale, sq]
    rfl
  have right : pair w (fun i j => e i j * u j) = avg w (fun i => u i ^ 2) := by
    rw [← left, pair, pair, avg_swap w w (fun i j => e i j * u j)]
    apply congrArg (avg w)
    funext j
    apply congrArg (avg w)
    funext i
    simp only [e, symm i j]
  have hh' : 2 * avg w (fun i => u i ^ 2) ≤ avg w u := by
    have h' : pair w (fun i j => e i j * u i) + pair w (fun i j => e i j * u j) ≤ avg w u := by
      simpa only [pair, mul_add, avg_add, u] using hh
    rwa [left, right, ← two_mul] at h'
  let m := avg w u
  have t := avg_mono (w := w) (f := fun i => (2 * m) * u i)
    (g := fun i => u i ^ 2 + m ^ 2) hw fun i => by nlinarith [sq_nonneg (u i - m)]
  rw [avg_scale, avg_add, avg_const hs] at t
  change 2 * m * m ≤ _ + m ^ 2 at t
  change _ ≤ m at hh'
  change m ≤ 1 / 2
  nlinarith

theorem point_slack {x D : ℝ} (hx : 0 ≤ x) (hu : x ≤ D) :
    x ^ 2 + max 0 (D - 1 / 3) * x ≤ D * x + (max 0 (D - 1 / 3) * D) * far x := by
  have h0 := mul_nonneg (le_max_left 0 (D - 1 / 3)) (sub_nonneg.mpr hu)
  have h1 := mul_nonneg hx (sub_nonneg.mpr hu)
  unfold far
  split
  · nlinarith
  · rcases le_total 0 (D - 1 / 3) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

/-- An upper bound on the second moment, with a correction from the triangle condition. -/
theorem moment_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : I → I → ℝ) (symm : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j + d i k + d j k ≤ 1) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ i j, d i j ∈ Set.Icc (0 : ℝ) D) :
    pair w (fun i j => d i j ^ 2) ≤
    D * pair w d - max 0 (D - 1 / 3) * max 0 (pair w d - D / 2) := by
  let c := max 0 (D - 1 / 3)
  have hu := pair_mono (w := w) (f := fun i j => d i j ^ 2 + c * d i j)
    (g := fun i j => D * d i j + c * D * far (d i j)) hw
    fun i j => point_slack (hd i j).1 (hd i j).2
  have he := mul_le_mul_of_nonneg_left (pair_far hw hs d symm tri)
    (mul_nonneg (le_max_left 0 (D - 1 / 3)) hD)
  rcases le_total 0 (pair w d - D / 2) with h | h
  · rw [max_eq_right h]
    simp only [c, pair, avg_add, avg_scale] at hu he ⊢
    linarith
  · rw [max_eq_left h, mul_zero, sub_zero]
    have t := pair_mono (w := w) (f := fun i j => d i j ^ 2) (g := fun i j => D * d i j)
      hw fun i j => by rw [sq]; exact mul_le_mul_of_nonneg_right (hd i j).2 (hd i j).1
    simpa only [pair, avg_scale] using t

/-- Half the probability of disagreement of two columns under a row law. -/
def cut (x y : Bool) : ℝ := if x = y then 0 else 1 / 2

def dist (v : A → ℝ) (X : A → I → Bool) (i j : I) :=
  avg v fun a => cut (X a i) (X a j)

theorem cut_triangle (x y z : Bool) : cut x y + cut x z + cut y z ≤ 1 := by
  cases x <;> cases y <;> cases z <;> simp [cut] <;> linarith

omit [Fintype I] in
theorem dist_tri {v : A → ℝ} (hv : ∀ a, 0 ≤ v a) (sv : ∑ a, v a = 1) (X : A → I → Bool)
    (i j k : I) : dist v X i j + dist v X i k + dist v X j k ≤ 1 := by
  have t := avg_mono (w := v)
    (f := fun a => cut (X a i) (X a j) + cut (X a i) (X a k) + cut (X a j) (X a k))
    (g := fun _ => 1) hv fun a => cut_triangle _ _ _
  rwa [avg_add, avg_add, avg_const sv] at t

def bit (x : Bool) : ℝ := if x then 1 else 0

theorem cut_eq (x y : Bool) :
    cut x y = (1 / 2) * bit x + (1 / 2) * bit y - bit x * bit y := by
  cases x <;> cases y <;> simp [cut, bit]; ring

def score (w : I → ℝ) (x : I → Bool) := avg w (fun i => bit (x i))

theorem score_pair {w : I → ℝ} (hs : ∑ i, w i = 1) (x : I → Bool) :
    pair w (fun i j => cut (x i) (x j)) = score w x - score w x ^ 2 := by
  simp only [pair, cut_eq, avg_sub, avg_add, avg_const hs, avg_scale, score]
  rw [show (fun i => bit (x i) * avg w (fun j => bit (x j))) =
    (fun i => avg w (fun j => bit (x j)) * bit (x i)) from funext fun i => mul_comm _ _]
  rw [avg_scale]
  ring

theorem mean_dist {w : I → ℝ} (hs : ∑ i, w i = 1) (v : A → ℝ) (X : A → I → Bool) :
    pair w (dist v X) = avg v (fun a => score w (X a)) - avg v (fun a => score w (X a) ^ 2) := by
  unfold pair dist
  simp_rw [avg_swap w v]
  rw [← avg_sub]
  exact congrArg (avg v) (funext fun a => score_pair hs (X a))

end TwelveColumnBound
