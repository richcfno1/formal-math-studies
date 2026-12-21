import BlockDefs

namespace BlockBound
open Finset
variable {Ω I : Type} [Fintype Ω]

theorem mean_plus (f g : Ω → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean, sum_add_distrib, add_div]
  rfl

theorem mean_minus (f g : Ω → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean, sum_sub_distrib, sub_div]
  rfl

theorem mean_scale (a : ℝ) (f : Ω → ℝ) : mean (fun x => a * f x) = a * mean f := by
  rw [mean, ← mul_sum, mul_div_assoc]
  rfl

theorem mean_const [Nonempty Ω] (a : ℝ) : mean (fun _ : Ω => a) = a := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem mean_equiv (f g : Ω → ℝ) (e : ∀ x, f x = g x) : mean f = mean g := by
  rw [funext e]

theorem mean_le {f g : Ω → ℝ} (e : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => e i) (by positivity)

theorem mean_sum [Fintype I] (f : Ω → I → ℝ) :
    mean (fun x => ∑ i, f x i) = ∑ i, mean (fun x => f x i) := by
  simp only [mean, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

theorem mean_pair [Fintype I] (f : Ω → I → ℝ) :
    mean (fun p : Ω × I => f p.1 p.2) = mean (fun x => mean (fun y => f x y)) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem mean_swap (f : Ω → Ω → ℝ) :
    mean (fun x => mean (fun y => f y x)) = mean (fun x => mean (fun y => f x y)) := by
  simp only [mean, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

theorem mean_nonnegative {f : Ω → ℝ} (p : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun i _ => p i) (by positivity)

variable [DecidableEq I]

noncomputable def absent (S : Ω → Finset I) (x : Ω) (i : I) : ℝ :=
  if i ∈ S x then 0 else 1

def Sparse (S : Ω → Finset I) : Prop :=
  ∀ i : I, 2 * (univ.filter fun x => i ∈ S x).card ≤ Fintype.card Ω

theorem mean_absent [Nonempty Ω] {S : Ω → Finset I} (hs : Sparse S) (i : I) :
    (1:ℝ) / 2 ≤ mean (fun x => absent S x i) := by
  unfold mean absent
  have p : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have eq (x) : (if i ∈ S x then (0:ℝ) else 1) = if i ∉ S x then 1 else 0 := by simp
  simp only [eq, sum_boole]
  have e := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun x => i ∈ S x)
  rw [card_univ] at e
  have hi := hs i
  have t : Fintype.card Ω ≤ 2 * (univ.filter fun x => i ∉ S x).card := by omega
  rw [le_div_iff₀ p]
  have t' : (Fintype.card Ω : ℝ) ≤ 2 * ((univ.filter fun x => i ∉ S x).card : ℝ) :=
    by exact_mod_cast t
  linarith

theorem mask_lower [Fintype I] [Nonempty Ω] {S : Ω → Finset I} (hs : Sparse S)
    (w : I → ℝ) (p : ∀ i, 0 ≤ w i) :
    (∑ i, w i) / 2 ≤ mean (fun x => ∑ i, w i * absent S x i) := by
  rw [mean_sum (fun x i => w i * absent S x i), div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mean_scale]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using mean_absent hs i) (p i)

omit [Fintype Ω] in
theorem mask_eq [Fintype I] (w : I → ℝ) (S : Ω → Finset I) (x : Ω) :
    ∑ i, w i * absent S x i = ∑ i ∈ univ \ S x, w i := by
  rw [show univ \ S x = univ.filter (fun i => i ∉ S x) by ext; simp, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ S x <;> simp [absent, h]

end BlockBound
