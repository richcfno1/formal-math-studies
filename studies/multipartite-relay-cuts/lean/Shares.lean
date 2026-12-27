import Resource
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I : Type} [Fintype I]

def Shares (b : I → ℝ) (c x : I → I → ℝ) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i j + x j i ≤ c i j) ∧ ∀ i, b i ≤ ∑ j, x i j

def Cut (c : I → I → ℝ) (U : Finset I) :=
  ∑ i, ∑ j, if i ∈ U ∨ j ∈ U then c i j/2 else 0

def Cuts (b : I → ℝ) (c : I → I → ℝ) := ∀ U, need b U ≤ Cut c U

omit [Fintype I] in
def account (c : I → I → ℝ) (hc : ∀ i j, 0 ≤ c i j) : Pool I (I × I) where
  left := Prod.fst
  right := Prod.snd
  cost t := c t.1 t.2 / 2
  pos t := div_nonneg (hc _ _) (by norm_num)

variable {c : I → I → ℝ} (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)

include hc in
theorem account_cut (U : Finset I) : supply (account c hc) univ U = Cut c U := by
  rw [supply,Fintype.sum_prod_type]
  rfl

include hc in
theorem account_row (x : I × I → ℝ) (i : I) :
    (∑ t, credit (account c hc) t (x t) i) = ∑ j, (x (i,j) + (c j i/2-x (j,i))) := by
  have h (a b : I) : credit (account c hc) (a,b) (x (a,b)) i =
      (if a=i then x (a,b) else 0) + (if b=i then c a b/2-x (a,b) else 0) := by rfl
  simp only [Fintype.sum_prod_type,h,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp
  · simp

include hc hs in
theorem share_test (b : I → ℝ) : (∃ x, Shares b c x) ↔ Cuts b c := by
  let P := account c hc
  have eq : Cuts b c ↔ Hall P univ b := by
    unfold Cuts Hall P
    simp_rw [account_cut]
  rw [eq,← distribution]
  constructor
  · rintro ⟨x,hx,hc1,hb⟩
    refine ⟨fun t => x t.1 t.2/2,?_,?_⟩
    · rintro ⟨i,j⟩ _
      change 0 ≤ x i j/2 ∧ x i j/2 ≤ c i j/2
      constructor <;> linarith [hx i j,hx j i,hc1 i j]
    · intro i
      apply le_trans (hb i)
      unfold P
      rw [account_row]
      exact sum_le_sum fun j _ => by dsimp; linarith [hc1 j i]
  · rintro ⟨x,hx,hb⟩
    have he (i j : I) : 0 ≤ x (i,j) ∧ x (i,j) ≤ c i j/2 := hx (i,j) (mem_univ _)
    refine ⟨fun i j => x (i,j)+(c j i/2-x (j,i)),?_,?_,?_⟩
    · intro i j
      exact add_nonneg (he i j).1 (sub_nonneg.mpr (he j i).2)
    · intro i j
      linarith [hs i j]
    · intro i
      rw [← account_row hc]
      exact hb i

end Relay
