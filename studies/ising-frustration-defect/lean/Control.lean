import Replicas

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

def Window (S : Finset E) (t u : E → ℝ) := ∀ i ∈ S, |u i| ≤ t i ∧ t i < 1

def floorFactor (t : E → ℝ) (S : Finset E) := ∏ i ∈ S, (1 - t i ^ 2)
def roofFactor (t : E → ℝ) (S : Finset E) := ∏ i ∈ S, (1 + t i ^ 2)
def doubleWeight (t : E → ℝ) (B : Finset E) := ∏ i ∈ B, (2 * t i)
def cycles (c : E → Spin G) (t : E → ℝ) (S : Finset E) :=
  ∑ B ∈ reps c unitSpin S, doubleWeight t B

theorem t_nonneg (w : Window S t u) {i : E} (hi : i ∈ S) :
    0 ≤ t i := (abs_nonneg _).trans (w i hi).1

theorem t_window (w : Window S t u) : Window S t t := by
  intro i hi
  exact ⟨(abs_of_nonneg (t_nonneg w hi)).le, (w i hi).2⟩

theorem price_piece_nonneg (w : Window S t u) (he : |e| ≤ 1) (hB : B ⊆ S) :
    0 ≤ shortfall t u e B := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => abs_nonneg _)
    he |>.trans (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => (w i (hB hi)).1)

theorem price_nonneg (c : E → Spin G) (a : Spin G) (w : Window S t u) (he : |e| ≤ 1) :
    0 ≤ price c a S t u e :=
  sum_nonneg fun _ hB => price_piece_nonneg w he (mem_atoms.mp hB).1

theorem sq_bound (w : Window S t u) {i : E} (hi : i ∈ S) : t i ^ 2 < 1 := by
  nlinarith [t_nonneg w hi, (w i hi).2]

theorem floor_pos (w : Window S t u) : 0 < floorFactor t S :=
  prod_pos fun _ hi => sub_pos.mpr (sq_bound w hi)

theorem roof_one (t : E → ℝ) (S : Finset E) : 1 ≤ roofFactor t S :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

theorem active_range (c : E → Spin G) (w : Window S t u) (y : G) {i : E} (hi : i ∈ S) :
    0 ≤ active c t u y i ∧ active c t u y i ≤ 2 * t i := by
  have h : |u i * c i y| ≤ t i := by
    rw [abs_mul, spin_abs, mul_one]
    exact (w i hi).1
  unfold active
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem rest_range (c : E → Spin G) (w : Window S t u) (y : G) {i : E} (hi : i ∈ S) :
    1 - t i ^ 2 ≤ rest c t u y i ∧ rest c t u y i ≤ 1 + t i ^ 2 := by
  have h : |t i * (u i * c i y)| ≤ t i ^ 2 := by
    rw [abs_mul, abs_of_nonneg (t_nonneg w hi), abs_mul, spin_abs, mul_one, sq]
    exact mul_le_mul_of_nonneg_left (w i hi).1 (t_nonneg w hi)
  unfold rest
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem rest_prod (c : E → Spin G) (w : Window S t u) (y : G) (B : Finset E) :
    floorFactor t S ≤ ∏ i ∈ S \ B, rest c t u y i ∧
    (∏ i ∈ S \ B, rest c t u y i) ≤ roofFactor t S := by
  have hp : ∀ i ∈ S, 0 ≤ 1 - t i ^ 2 := fun _ hi => sub_nonneg.mpr (sq_bound w hi).le
  constructor
  · exact (prod_le_prod_of_subset_of_le_one₀ sdiff_subset hp
      (fun i _ _ => sub_le_self _ (sq_nonneg _))).trans
        (prod_le_prod₀ (fun i hi => hp i (sdiff_subset hi))
          fun i hi => (rest_range c w y (sdiff_subset hi)).1)
  · exact (prod_le_prod₀
      (fun i hi => (hp i (sdiff_subset hi)).trans (rest_range c w y (sdiff_subset hi)).1)
      (fun i hi => (rest_range c w y (sdiff_subset hi)).2)).trans
        (prod_le_prod_of_subset_of_one_le₀ sdiff_subset (fun _ _ => by positivity)
          fun _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem kernel_nonneg (c : E → Spin G) (a : Spin G) (w : Window S t u) (he : |e| ≤ 1)
    (hB : B ⊆ S) (y : G) : 0 ≤ kernel c a t u e B y := by
  have hx : e * a y ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, spin_abs, mul_one]
    exact he
  exact mul_nonneg (sub_nonneg.mpr hx)
    (prod_nonneg fun i hi => (active_range c w y (hB hi)).1)

theorem double_nonneg (w : Window S t u) (hB : B ⊆ S) :
    0 ≤ doubleWeight t B :=
  prod_nonneg fun i hi => mul_nonneg (by norm_num) (t_nonneg w (hB hi))

variable [Fintype G]

theorem term_nonneg (c : E → Spin G) (a : Spin G) (w : Window S t u) (he : |e| ≤ 1)
    (hB : B ⊆ S) : 0 ≤ term c a S t u e B :=
  avg_nonneg fun y => mul_nonneg (kernel_nonneg c a w he hB y)
    ((floor_pos w).le.trans (rest_prod c w y B).1)

theorem term_lower (w : Window S t u) (he : |e| ≤ 1) (hb : B ∈ atoms c a S) :
    shortfall t u e B * floorFactor t S ≤ term c a S t u e B := by
  obtain ⟨hB, hir⟩ := mem_atoms.mp hb
  rw [← core_cost hir, ← avg_mul]
  exact avg_mono fun y =>
    mul_le_mul_of_nonneg_left (rest_prod c w y B).1 (kernel_nonneg c a w he hB y)

theorem term_upper (w : Window S t u) (he : |e| ≤ 1) (hB : B ⊆ S)
    (hD : D ⊆ B) (hd : Irred c a D) :
    term c a S t u e B ≤ shortfall t u e D * doubleWeight t (B \ D) * roofFactor t S := by
  rw [← core_cost hd, ← avg_mul, ← avg_mul]
  refine avg_mono fun y => ?_
  have hb : kernel c a t u e B y =
      kernel c a t u e D y * ∏ i ∈ B \ D, active c t u y i := by
    unfold kernel
    rw [mul_assoc, mul_comm (∏ i ∈ D, _), prod_sdiff hD]
  have hh := kernel_nonneg c a w he (hD.trans hB) y
  refine mul_le_mul ?_ (rest_prod c w y B).2
    ((floor_pos w).le.trans (rest_prod c w y B).1)
    (mul_nonneg hh (double_nonneg w (sdiff_subset.trans hB)))
  rw [hb]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ hi => (active_range c w y (hB (sdiff_subset hi))).1)
    fun _ hi => (active_range c w y (hB (sdiff_subset hi))).2) hh

theorem part_pos (c : E → Spin G) (w : Window S t u) : 0 < part c u S := by
  have p (x : G) : 0 < weight c u S x := by
    apply prod_pos
    intro i hi
    have h : |u i * c i x| < 1 := by
      rw [abs_mul, spin_abs, mul_one]
      exact lt_of_le_of_lt (w i hi).1 (w i hi).2
    linarith [(abs_lt.mp h).1]
  exact div_pos (sum_pos (fun x _ => p x) univ_nonempty)
    (by exact_mod_cast Fintype.card_pos (α := G))

end Frustration
