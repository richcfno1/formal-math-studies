import StencilCost

/-! Exact minimax interpretation, including nonlinear reconstruction rules. -/

noncomputable section
namespace Stencil
open Finset Polynomial

variable {I : Type*} [Fintype I] [LinearOrder I]

def target (k : ℕ) (P : ℝ[X]) : ℝ :=
  ((derivative^[k] P).eval 0) / k.factorial

def weight (k : ℕ) (x : Nodes I) (i : I) : ℝ :=
  ((-1:ℝ)^(Fintype.card I-(k+1))) *
    (∑ s ∈ choices k i, ∏ j ∈ s, x j) / ∏ j ∈ others i, (x i-x j)

def estimate (k : ℕ) (x y : Nodes I) : ℝ := ∑ i, weight k x i * y i

def Bounds (k : ℕ) (x : Nodes I) (A : Nodes I → ℝ) (R : ℝ) : Prop :=
  ∀ (P : ℝ[X]), P.degree < (Fintype.card I : WithBot ℕ) →
    ∀ y, (∀ i, |y i-P.eval (x i)| ≤ 1) → |A y-target k P| ≤ R

variable {x y : Nodes I} {k : ℕ}

theorem abs_weight (hx : Grid x) (k : ℕ) (i : I) : |weight k x i| = row k x i := by
  have hh : 0 ≤ ∑ s ∈ choices k i, ∏ j ∈ s, x j :=
    sum_nonneg fun s _ => prod_nonneg fun j _ => (hx.2 j).1.le
  rw [weight,abs_div,abs_mul,abs_pow,abs_of_nonneg hh,abs_prod]
  simp [row,term,den,gap,div_eq_mul_inv,sum_mul]

theorem reproduces (hx : Grid x) (hk : k < Fintype.card I) {P : ℝ[X]}
    (hp : P.degree < (Fintype.card I : WithBot ℕ)) :
    target k P = estimate k x (fun i => P.eval (x i)) := by
  have hi : Set.InjOn x (↑(univ : Finset I)) := hx.1.injective.injOn
  have hd : P.degree < ((univ : Finset I).card : WithBot ℕ) := by simpa using hp
  have h := Lagrange.eval_iterate_derivative_eq_sum hi hd (k := k) (by simpa using hk) (0:ℝ)
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [target,h,mul_div_cancel_left₀ _ hf,estimate]
  simp only [card_univ]
  apply sum_congr rfl
  intro i _
  have he : (∑ s ∈ choices k i, ∏ j ∈ s, (0-x j)) =
      (-1:ℝ)^(Fintype.card I-(k+1)) * ∑ s ∈ choices k i, ∏ j ∈ s, x j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    have hn := (mem_powersetCard.mp hs).2
    simp [prod_neg,hn]
  unfold choices others at he
  rw [he,weight]
  unfold choices others
  ring

theorem achieve (hx : Grid x) (hk : k < Fintype.card I) :
    Bounds k x (estimate k x) (cost k x) := by
  intro P hp y hy
  rw [reproduces hx hk hp,estimate,estimate,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_weight hx]
  exact mul_le_of_le_one_right (row_nonneg hx i k) (hy i)

theorem adverse (hx : Grid x) (hk : k < Fintype.card I) :
    ∃ P : ℝ[X], P.degree < (Fintype.card I : WithBot ℕ) ∧
      (∀ i, |P.eval (x i)| = 1) ∧ target k P = cost k x := by
  let t (i : I) : ℝ := if 0 ≤ weight k x i then 1 else -1
  let P := Lagrange.interpolate univ x t
  have hi : Set.InjOn x (↑(univ : Finset I)) := hx.1.injective.injOn
  have hp : P.degree < (Fintype.card I : WithBot ℕ) := by
    simpa [P] using Lagrange.degree_interpolate_lt t hi
  have hh (i : I) : P.eval (x i) = t i := Lagrange.eval_interpolate_at_node t hi (mem_univ i)
  refine ⟨P,hp,?_,?_⟩
  · intro i
    rw [hh]
    unfold t
    split <;> norm_num
  rw [reproduces hx hk hp,estimate,cost]
  apply sum_congr rfl
  intro i _
  rw [hh,← abs_weight hx]
  unfold t
  split
  next h => rw [abs_of_nonneg h,mul_one]
  next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

theorem unbeatability (hx : Grid x) (hk : k < Fintype.card I)
    {A : Nodes I → ℝ} {R : ℝ} (ha : Bounds k x A R) : cost k x ≤ R := by
  obtain ⟨P,hp,hm,ht⟩ := adverse hx hk
  have h₁ := ha P hp (fun _ => 0) (fun i => by simp [hm])
  have h₂ := ha (-P) (by rwa [degree_neg]) (fun _ => 0) (fun i => by simp [hm])
  have hn : target k (-P) = -target k P := by
    rw [reproduces hx hk (by rwa [degree_neg] : (-P).degree < (Fintype.card I : WithBot ℕ)),
      reproduces hx hk hp,estimate,estimate]
    simp
  rw [hn,ht] at h₂
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end Stencil
