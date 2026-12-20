import Maximum
import Failure

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def Conjecture29 : Prop :=
  ∀ k : ℕ, 8≤k → ∀ a : ℕ → ℕ, Source ((Icc 1 k).erase (k-2)) a →
    ∀ n : ℕ, k+2<n → a (n+1)=a n+a (n-k)

theorem journal : Conjecture29 :=
  fun _ h _ p _ t => recurrence p h t.le

theorem sharp_start (p : Source (band k 2) a) (hk : 8≤k) :
    a (k+1+1) ≠ a (k+1)+a (k+1-k) := by
  rw [jump2 p (by omega),jump1 p (by omega),show k+1-k=1 by omega,start p]
  omega

theorem sharp_parameter :
    ∃ a, Source ((Icc 1 7).erase (7-2)) a ∧
      (∀ n, 7+2<n → n<22 → a (n+1)=a n+a (n-7)) ∧
      a 23=205 ∧ a 22+a (22-7)=203 := by
  have p := construction (band 7 2)
  exact ⟨_,p,fun _ h t => before_failure p h.le t,exact_failure p⟩

theorem sharp_bound (p : Source (band k 2) a) (hk : 8≤k) (m : ℕ) :
    IsGreatest {x : ℕ | Rep (band k 2) a m x} (chain k m) ∧ chain k m<a (m+2) := by
  obtain ⟨L,h,e,_⟩ := attained p hk m
  refine ⟨⟨⟨L,h,e⟩,?_⟩,by rw [formula p hk (by omega)];exact span hk m⟩
  rintro x ⟨T,q,rfl⟩
  exact dominates p (by omega) q (fun _ b _ => formula p hk b)

end
end Lid
