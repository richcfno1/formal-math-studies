import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Independent Bernoulli masks on a fixed finite set of item labels. -/

noncomputable section
namespace Tail
open Finset

structure Mask (I : Type) where
  miss : I → ℝ
  lo : ∀ i, 0 ≤ miss i
  hi : ∀ i, miss i ≤ 1

variable {I : Type} [Fintype I] (f g : Mask I)

def join : Mask I where
  miss i := f.miss i * g.miss i
  lo i := mul_nonneg (f.lo i) (g.lo i)
  hi i := (mul_le_of_le_one_right (f.lo i) (g.hi i)).trans (f.hi i)

def noneP := ∏ i, f.miss i

theorem none_bounds : 0 ≤ noneP f ∧ noneP f ≤ 1 :=
  ⟨prod_nonneg fun i _ => f.lo i, prod_le_one₀ (fun i _ => f.lo i) fun i _ => f.hi i⟩

theorem none_join : noneP (join f g) = noneP f * noneP g := by
  simp [join,noneP,prod_mul_distrib]

variable [DecidableEq I]

def weight (S : Finset I) := ∏ i, if i ∈ S then 1-f.miss i else f.miss i

def avg (F : Finset I → ℝ) := ∑ S, weight f S * F S

theorem weight_nn (S : Finset I) : 0 ≤ weight f S :=
  prod_nonneg fun i _ => by split; exact sub_nonneg.mpr (f.hi i); exact f.lo i

theorem weight_nil : weight f ∅ = noneP f := by simp [weight,noneP]

theorem binary_prod (a b : I → ℝ) :
    (∑ S : Finset I, ∏ i, if i ∈ S then a i else b i) = ∏ i, (a i + b i) := by
  rw [prod_add,powerset_univ]
  apply sum_congr rfl
  intro S _
  rw [prod_ite]
  congr 2
  · ext; simp
  · ext; simp

theorem factor (a b : I → ℝ) :
    avg f (fun S => ∏ i, if i ∈ S then a i else b i) =
      ∏ i, ((1-f.miss i)*a i + f.miss i*b i) := by
  rw [← binary_prod]
  apply sum_congr rfl
  intro S _
  rw [weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split <;> rfl

theorem total : ∑ S, weight f S = 1 := by
  unfold weight
  rw [binary_prod]
  simp

theorem avg_const (x : ℝ) : avg f (fun _ => x) = x := by
  rw [avg,← sum_mul,total,one_mul]

theorem avg_add (F G : Finset I → ℝ) :
    avg f (fun S => F S + G S) = avg f F + avg f G := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (F G : Finset I → ℝ) :
    avg f (fun S => F S - G S) = avg f F - avg f G := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (F : Finset I → ℝ) :
    avg f (fun S => c * F S) = c * avg f F := by
  simp only [avg,mul_sum,mul_left_comm c]

theorem avg_mono {F G : Finset I → ℝ} (h : ∀ S, F S ≤ G S) : avg f F ≤ avg f G :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (weight_nn f S)

theorem avg_single (A : Finset I) (c : ℝ) :
    avg f (fun S => if S = A then c else 0) = weight f A * c := by
  simp [avg]

theorem avg_active (c : ℝ) :
    avg f (fun S => if S = ∅ then 0 else c) = (1-noneP f) * c := by
  have he : (fun S : Finset I => if S = ∅ then 0 else c) =
      fun S => c - (if S = ∅ then c else 0) := by ext; split <;> simp
  rw [he,avg_sub,avg_const,avg_single,weight_nil]
  ring

theorem joint_factor (a b : I → ℝ) :
    avg f (fun S => avg g (fun T => ∏ i, if i ∈ S ∪ T then a i else b i)) =
      avg (join f g) (fun S => ∏ i, if i ∈ S then a i else b i) := by
  have h (S : Finset I) :
      avg g (fun T => ∏ i, if i ∈ S ∪ T then a i else b i) =
        ∏ i, if i ∈ S then a i else ((1-g.miss i)*a i + g.miss i*b i) := by
    have he : (fun T => ∏ i, if i ∈ S ∪ T then a i else b i) =
        fun T : Finset I => ∏ i, if i ∈ T then a i else (if i ∈ S then a i else b i) := by
      ext T
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [hi]
    rw [he,factor]
    apply prod_congr rfl
    intro i _
    split <;> ring
  simp_rw [h]
  rw [factor,factor]
  apply prod_congr rfl
  intro i _
  simp only [join]
  ring

theorem avg_join (F : Finset I → ℝ) :
    avg f (fun S => avg g (fun T => F (S ∪ T))) = avg (join f g) F := by
  have h (A : Finset I) : avg f (fun S => avg g (fun T =>
      if S ∪ T = A then 1 else 0)) = avg (join f g) (fun S => if S = A then 1 else 0) := by
    let a (i : I) : ℝ := if i ∈ A then 1 else 0
    let b (i : I) : ℝ := if i ∉ A then 1 else 0
    have he (S : Finset I) : (∏ i, if i ∈ S then a i else b i) = if S = A then 1 else 0 := by
      have hh (i : I) : (if i ∈ S then a i else b i) =
          if (i ∈ S ↔ i ∈ A) then 1 else 0 := by
        by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ A <;> simp [h₁,h₂,a,b]
      simp_rw [hh]
      rw [prod_boole]
      simp [Finset.ext_iff]
    simpa only [he] using joint_factor f g a b
  calc
    _ = ∑ A, avg f (fun S => avg g (fun T => if S ∪ T = A then 1 else 0)) * F A := by
      simp only [avg,sum_mul,mul_assoc]
      rw [sum_comm (s := (univ : Finset (Finset I))) (f := fun A S =>
        weight f S * ∑ T, weight g T * ((if S ∪ T = A then 1 else 0)*F A))]
      apply sum_congr rfl
      intro S _
      rw [← mul_sum,sum_comm]
      simp
    _ = _ := by simp only [h,avg_single,mul_one]; rfl


theorem singleton_mass (i : I) :
    weight f {i} = (∏ j ∈ univ.erase i, f.miss j) * (1-f.miss i) := by
  unfold weight
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [mem_singleton,ite_true]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1]

theorem singleton_bounds (i : I) :
    noneP f * (1-f.miss i) ≤ weight f {i} ∧ weight f {i} ≤ 1-f.miss i := by
  have hlo := prod_nonneg (s := univ.erase i) (fun j _ => f.lo j)
  have hhi := prod_le_one₀ (s := univ.erase i) (fun j _ => f.lo j) (fun j _ => f.hi j)
  have he : noneP f = (∏ j ∈ univ.erase i, f.miss j) * f.miss i :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [singleton_mass,he]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlo (f.hi i))
    (sub_nonneg.mpr (f.hi i)),mul_le_of_le_one_left (sub_nonneg.mpr (f.hi i)) hhi⟩

omit [Fintype I] in
theorem union_bound (R : Finset I) :
    1-(∏ j ∈ R, f.miss j) ≤ ∑ j ∈ R, (1-f.miss j) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h := prod_le_one₀ (s := R) (fun j _ => f.lo j) (fun j _ => f.hi j)
    linarith [mul_nonneg (sub_nonneg.mpr (f.hi i)) (sub_nonneg.mpr h)]

theorem few_active (R : Finset I) {F : Finset I → ℝ} {c : ℝ}
    (hf : ∀ S, 0 ≤ F S) (hc : 0 ≤ c) (h : ∀ i ∈ R, c ≤ F {i}) :
    noneP f * (∑ j ∈ R, (1-f.miss j)) * c ≤ avg f F := by
  rw [avg]
  calc
    _ ≤ ∑ j ∈ R, weight f {j} * F {j} := by
      rw [mul_sum,sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul (singleton_bounds f i).1 (h i hi)
        hc (weight_nn f _))
    _ = ∑ S ∈ R.image (fun j => {j}), weight f S * F S := by
      rw [sum_image]
      intro _ _ _ _ h'
      simpa using h'
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      mul_nonneg (weight_nn f _) (hf _))

end Tail
