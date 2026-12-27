import Border
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

def Upper (A : Matrix I I F) : Prop := ∀ i j, ¬ i ≤ j → A i j = 0
def Strict (A : Matrix I I F) : Prop := ∀ i j, ¬ i < j → A i j = 0
def Diag (a : I → F) (A : Matrix I I F) : Prop := Upper A ∧ ∀ i, A i i = a i
def Separate (a b : I → F) : Prop := ∀ i j, i < j → a i ≠ a j ∨ b i ≠ b j
def Solves (a b : I → F) (Z A B : Matrix I I F) : Prop :=
  Diag a A ∧ Diag b B ∧ A*B-B*A = Z

def Onto (a b : I → F) : Prop :=
  ∀ Z : Matrix I I F, Strict Z → ∃ A B, Solves a b Z A B

omit [Fintype I] in
theorem on_edge (A B : Matrix I I F) (ha : Upper A) (hb : Upper B)
    (i k j : I) (h : ¬ (i ≤ k ∧ k ≤ j)) : A i k * B k j = 0 := by
  by_cases hg : i ≤ k
  · rw [hb k j (fun ht => h ⟨hg,ht⟩),mul_zero]
  rw [ha i k hg,zero_mul]

theorem mul_off (ha : Upper A) (hb : Upper B) (h : ¬ i ≤ j) : (A*B) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => on_edge _ _ ha hb _ _ _
    (fun hh => h (le_trans hh.1 hh.2))

theorem mul_diag (ha : Upper A) (hb : Upper B) (i : I) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk =>
    on_edge _ _ ha hb _ _ _ (fun hh => hk (le_antisymm hh.2 hh.1))

theorem strict_comm (ha : Upper A) (hb : Upper B) : Strict (A*B-B*A) := by
  intro i j h
  rw [Matrix.sub_apply]
  by_cases hg : i ≤ j
  · have e := eq_of_le_of_not_lt hg h
    subst j
    rw [mul_diag ha hb,mul_diag hb ha,mul_comm,sub_self]
  rw [mul_off ha hb hg,mul_off hb ha hg,sub_self]

omit [PartialOrder I] in
theorem bracket_matrix (A B : Matrix I I F) :
    bracket A.mulVecLin B.mulVecLin = (A*B-B*A).mulVecLin := by
  apply LinearMap.ext
  intro v
  simp only [bracket,LinearMap.sub_apply,comp_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,Matrix.sub_mulVec]

theorem diagonal_action (ha : Upper A) (v : I → F) (h : ∀ k, i < k → v k = 0) :
    A.mulVecLin v i = A i i * v i := by
  change (∑ k, A i k * v k) = _
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro k _ hk
  by_cases hg : i ≤ k
  · rw [h k (lt_of_le_of_ne hg hk.symm),mul_zero]
  rw [ha _ _ hg,zero_mul]

theorem maximal_nonzero {v : I → F} (h : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ∀ k, i < k → v k = 0 := by
  classical
  have hn : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra g
    exact h (funext fun i => by
      by_contra hh
      exact g ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩⟩)
  obtain ⟨i,hi,hm⟩ := Finset.exists_maximal hn
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  intro k hk
  by_contra hg
  exact hk.not_ge (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hg⟩) hk.le)

theorem triangular_inverse (ha : Upper A) (hd : ∀ i, A i i ≠ 0) :
    Function.Surjective A.mulVecLin := by
  rw [← LinearMap.injective_iff_surjective,← ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra h
  obtain ⟨i,hi,hh⟩ := maximal_nonzero h
  have eq := diagonal_action ha v hh
  rw [mem_ker.mp hv,Pi.zero_apply] at eq
  exact mul_ne_zero (hd i) hi eq.symm

theorem stack_injective (ha : Upper A) (hb : Upper B)
    (hc : ∀ i, A i i ≠ 0 ∨ B i i ≠ 0) :
    Function.Injective (stack A.mulVecLin B.mulVecLin) := by
  rw [← ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra h
  obtain ⟨i,hi,hh⟩ := maximal_nonzero h
  change (A.mulVecLin v,B.mulVecLin v) = (0,0) at hv
  obtain ⟨h1,h2⟩ := Prod.mk.inj hv
  rcases hc i with hg|hg
  · exact mul_ne_zero hg hi ((diagonal_action ha v hh).symm.trans (congrFun h1 i))
  · exact mul_ne_zero hg hi ((diagonal_action hb v hh).symm.trans (congrFun h2 i))

theorem row_surjective (ha : Upper A) (hb : Upper B)
    (hc : ∀ i, A i i ≠ 0 ∨ B i i ≠ 0) :
    Function.Surjective (row A.mulVecLin B.mulVecLin) := by
  classical
  let T : Matrix I I F := Matrix.of fun i j => if A j j = 0 then B i j else A i j
  have ht : Upper T := by
    intro i j h
    simp [T,ha _ _ h,hb _ _ h]
  have hd (i) : T i i ≠ 0 := by
    simp only [T,Matrix.of_apply]
    split
    next h => exact (hc i).resolve_left (not_not.mpr h)
    next h => exact h
  intro y
  obtain ⟨v,rfl⟩ := triangular_inverse ht hd y
  let u : I → F := fun j => if A j j = 0 then -v j else 0
  let w : I → F := fun j => if A j j = 0 then 0 else v j
  refine ⟨(u,w),?_⟩
  ext i
  change -(∑ j, B i j * u j) + (∑ j, A i j * w j) = ∑ j, T i j * v j
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A j j = 0 <;> simp [T,u,w,h]

end Pinned
