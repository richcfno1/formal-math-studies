import Word

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def avg (f : Word n → ℝ) : ℝ := (∑ x, f x) / 2^n

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
@[simp] theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := ite_eq_right h

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem avg_le {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

theorem avg_nonneg {f : Word n → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun w _ => h w) (by positivity)

theorem avg_eq {f g : Word n → ℝ} (h : ∀ w, f w = g w) : avg f = avg g :=
  congrArg avg (funext h)

@[simp] theorem avg_const (r : ℝ) : avg (n := n) (fun _ => r) = r := by
  simp [avg,Word]

theorem avg_add (f g : Word n → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_mul (c : ℝ) (f : Word n → ℝ) :
    avg (fun w => c * f w) = c * avg f := by simp [avg,← mul_sum,mul_div_assoc]

theorem avg_right (f : Word n → ℝ) (c : ℝ) :
    avg (fun w => f w * c) = avg f * c := by simp [avg,← sum_mul,div_mul_eq_mul_div]

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → Word n → ℝ) :
    avg (fun w => ∑ j ∈ s, f j w) = ∑ j ∈ s, avg (f j) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem avg_product (f : Fin n → Bool → ℝ) :
    avg (fun w => ∏ i, f i (w i)) = ∏ i, ((f i true + f i false)/2) := by
  unfold avg
  rw [← Fintype.prod_sum f,prod_div_distrib]
  simp

def prob (A : Word n → Prop) := avg fun w => flag (A w)

theorem prob_count (A : Word n → Prop) :
    prob A = ((univ.filter A).card : ℝ) / 2^n := by
  simp [prob,avg,flag]

theorem prob_le {A B : Word n → Prop} (h : ∀ w, A w → B w) : prob A ≤ prob B := by
  apply avg_le
  intro w
  by_cases ha : A w
  · rw [flag_true ha,flag_true (h w ha)]
  rw [flag_false ha]
  exact flag_nonneg _

theorem prob_nonneg (A : Word n → Prop) : 0 ≤ prob A :=
  avg_nonneg fun _ => flag_nonneg _

theorem prob_univ : prob (n := n) (fun _ => True) = 1 := by
  simp [prob,flag]

theorem union_bound {ι : Type} (s : Finset ι) (A : Word n → Prop) (B : ι → Word n → Prop)
    (h : ∀ w, A w → ∃ i ∈ s, B i w) : prob A ≤ ∑ i ∈ s, prob (B i) := by
  unfold prob
  rw [← avg_sum s (fun i w => flag (B i w))]
  apply avg_le
  intro w
  have nn : ∀ i ∈ s, 0 ≤ flag (B i w) := fun _ _ => flag_nonneg _
  by_cases ha : A w
  · obtain ⟨i,hi,hb⟩ := h w ha
    refine le_trans ?_ (single_le_sum nn hi)
    rw [flag_true ha,flag_true hb]
  rw [flag_false ha]
  exact sum_nonneg nn

end
end PN
