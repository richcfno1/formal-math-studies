import BaseRow

namespace Quadrant
noncomputable section
open Polynomial Finset
variable {i j n l s : ℕ} {r : Bool}

def A (l s : ℕ) := Q false l (l+s)
def B (l s : ℕ) := Q true l (l+1+s)

def cross (P V : ℕ → ℕ[X]) (s : ℕ) :=
  ∑ i ∈ range s, P i * V (s-1-i)

theorem a_zero (s : ℕ) : A 0 s = N s := by simp [A,N]

theorem a_small (l : ℕ) : A l 0 = ↑(catalan l) := by
  rw [A,Nat.add_zero,tiny (by omega)]

theorem b_small : B 0 0 = 1 := by
  rw [B,tiny (by decide)]
  simp

theorem a_bound (l s : ℕ) : (A l s).natDegree ≤ s-1 := by
  exact (cap _ _ _).trans (by simp; omega)

theorem b_bound (l s : ℕ) : (B l s).natDegree ≤ s-1 := by
  exact (cap _ _ _).trans (by simp; omega)

theorem a_step (l s : ℕ) :
    A (l+1) s = (∑ i ∈ range (l+1), ↑(catalan i)*A (l-i) s)
      + cross (A (l+1)) (A 0) s := by
  rw [A,show l+1+s=l+s+1 by omega,recursion,show l+s+1=l+1+s by omega,sum_range_add,cross]
  refine congrArg₂ (·+·) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    rw [term,tiny (r:=false) (l:=l+1) (n:=i) (by omega),A,
      show l+1-(i+1)=l-i by omega,show l+s-i=l-i+s by omega]
    simp
  apply sum_congr rfl
  intro i _
  rw [term,A,A,show l+s-(l+1+i)=0+(s-1-i) by omega,show l+1-(l+1+i+1)=0 by omega]
  simp

theorem b_step (l s : ℕ) :
    B l s = (∑ i ∈ range l, ↑(catalan i)*B (l-(i+1)) s) +
      cross (A l) (B 0) s + A l s := by
  rw [B,show l+1+s=l+s+1 by omega,recursion,sum_range_succ,sum_range_add,cross]
  refine congrArg₂ (·+·) ?_ ?_
  · refine congrArg₂ (·+·) ?_ ?_
    · apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [term,tiny (r:=false) (l:=l) (n:=i) (by omega),B,
        show l+s-i=l-(i+1)+1+s by omega]
      simp
    apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    rw [term,A,B,show l+s-(l+i)=0+1+(s-1-i) by omega,show l-(l+i+1)=0 by omega]
    simp
  rw [term,Nat.sub_self,tiny (n:=0) (by omega),A]
  simp

end
end Quadrant
