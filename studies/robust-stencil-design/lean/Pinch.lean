import Feasible

/-! Moving either extreme node strictly inward increases every row. -/

noncomputable section
namespace Stencil
open Finset

variable {I : Type*} [LinearOrder I] {x y : Nodes I} {a i j : I}

def factor (x : Nodes I) (i : I) (s : Finset I) (j : I) : ℝ :=
  (if j ∈ s then x j else 1) / gap x i j

def Pinch (x y : Nodes I) (a : I) : Prop :=
  (∀ j, j ≠ a → y j = x j) ∧
    ((∀ j, a ≤ j) ∧ x a < y a ∨ (∀ j, j ≤ a) ∧ y a < x a)

theorem pinch_gap (hx : Grid x) (hy : Grid y) (hp : Pinch x y a) (hj : j ≠ a) :
    gap y a j < gap x a j ∧ x a * gap y a j < y a * gap x a j := by
  have hpos := (hx.2 j).1
  rcases hp with ⟨he,h|h⟩
  · simp only [gap,abs_of_nonpos (sub_nonpos.mpr (hx.1.monotone (h.1 j))),
      abs_of_nonpos (sub_nonpos.mpr (hy.1.monotone (h.1 j)))]
    rw [he j hj]
    constructor <;> linarith only [h.2,mul_lt_mul_of_pos_right h.2 hpos]
  simp only [gap,abs_of_nonneg (sub_nonneg.mpr (hx.1.monotone (h.1 j))),
    abs_of_nonneg (sub_nonneg.mpr (hy.1.monotone (h.1 j)))]
  rw [he j hj]
  constructor <;> linarith only [h.2,mul_lt_mul_of_pos_right h.2 hpos]

theorem factor_strict (hx : Grid x) (hy : Grid y) (hp : Pinch x y a) (hij : i ≠ j)
    (he : i = a ∨ j = a) (s : Finset I) : factor x i s j < factor y i s j := by
  rw [factor,factor,div_lt_div_iff₀ (gap_pos hx hij) (gap_pos hy hij)]
  rcases he with rfl|rfl
  · rw [hp.1 j hij.symm]
    exact mul_lt_mul_of_pos_left (pinch_gap hx hy hp hij.symm).1
      (by split; exact (hx.2 j).1; exact one_pos)
  have hh := pinch_gap hx hy hp hij
  have hg (z : Nodes I) : gap z i j = gap z j i := abs_sub_comm _ _
  rw [hg,hg x]
  split
  · exact hh.2
  simpa using hh.1

theorem factor_weak (hx : Grid x) (hy : Grid y) (hp : Pinch x y a) (hij : i ≠ j)
    (s : Finset I) : factor x i s j ≤ factor y i s j := by
  by_cases he : i = a ∨ j = a
  · exact (factor_strict hx hy hp hij he s).le
  rw [not_or] at he
  simp [factor,gap,hp.1 i he.1,hp.1 j he.2]

variable [Fintype I] {k : ℕ}

theorem factor_product {s : Finset I} (hs : s ∈ choices k i) (x : Nodes I) :
    term x i s = ∏ j ∈ others i, factor x i s j := by
  have ht : s ⊆ others i := (mem_powersetCard.mp hs).1
  rw [term,den]
  unfold factor
  rw [prod_div_distrib,prod_ite_mem,inter_eq_right.mpr ht]

theorem pinch_strict [Nontrivial I] (hx : Grid x) (hy : Grid y) (hp : Pinch x y a)
    (hk : k < Fintype.card I) : cost k x < cost k y := by
  unfold cost row
  have hh : (univ : Finset I).Nonempty := ⟨a,mem_univ a⟩
  apply sum_lt_sum_of_nonempty hh
  intro i _
  apply sum_lt_sum_of_nonempty (choices_exist hk i)
  intro s hs
  rw [factor_product hs,factor_product hs]
  apply prod_lt_prod₀
  · intro j hj
    apply div_pos _ (gap_pos hx (other_iff.mp hj).symm)
    split
    · exact (hx.2 j).1
    exact one_pos
  · exact fun _ hj => factor_weak hx hy hp (other_iff.mp hj).symm s
  by_cases hi : i = a
  · obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,other_iff.mpr hj,factor_strict hx hy hp hj.symm (Or.inl hi) s⟩
  exact ⟨a,other_iff.mpr (Ne.symm hi),factor_strict hx hy hp hi (Or.inr rfl) s⟩

end Stencil
