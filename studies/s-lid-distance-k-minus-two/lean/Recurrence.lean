import Start
import Span

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def Agreement (a : ℕ → ℕ) (k m : ℕ) : Prop := ∀ i, 1≤i → i≤m → a i=term k i

def Safe (a : ℕ → ℕ) (k m : ℕ) : Prop :=
  Agreement a k m → ¬Rep (band k 2) a m (term k (m+2))

theorem safe_of_span (p : Source (band k 2) a) (hk : 7≤k) (h : chain k m<term k (m+2)) :
    Safe a k m := by
  rintro e ⟨L,u,v⟩
  have := dominates p (by omega) u e
  omega

theorem agreement (p : Source (band k 2) a) (hk : 7≤k)
    (ok : ∀ m, k+1≤m → m+2≤n → Safe a k m) : Agreement a k n := by
  intro i hi t
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases b : i≤k+2
    · exact begins p hk hi b
    cases i with
    | zero => omega
    | succ i =>
      have r := step (by omega : k+2≤i)
      rw [← ih i (by omega) (by omega) (by omega),← ih (i-k) (by omega) (by omega) (by omega)] at r
      rw [r]
      apply reduce_goal p (by decide) (by omega) (by omega)
      intro T w u
      refine ok (i-1) (by omega) (by omega) (fun _ g y => ih _ (by omega) g (by omega)) ⟨T,w,?_⟩
      rw [show i-1+2=i+1 by omega,r,u]

theorem formula (p : Source (band k 2) a) (hk : 8≤k) (hi : 1≤i) : a i=term k i :=
  agreement p (by omega) (fun _ _ _ => safe_of_span p (by omega) (span hk _)) i hi le_rfl

theorem recurrence (p : Source (band k 2) a) (hk : 8≤k) (hn : k+2≤n) :
    a (n+1)=a n+a (n-k) := by
  rw [formula p hk (by omega),step hn,formula p hk (by omega : 1≤n),
    formula p hk (by omega : 1≤n-k)]

end
end Lid
