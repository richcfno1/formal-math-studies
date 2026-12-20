import DistanceTwo

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

/-- Two envelopes. Only the lower estimate for the next term is used. -/
theorem bounds (p : Source (band k 1) a) (hk : 2≤k)
    (h : Legal (band k 1) m L) :
    (∑ j ∈ L,a j) < a m + a (m+1) ∧
    (k≤m → (∑ j ∈ L,a j) < a (m+2) + a (m+2-k)) ∧
    (∑ j ∈ L,a j) < a (m+3) := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases t : m<k
    · have g := short p h (by omega)
      have u := pos p (by omega : 1≤m+1)
      have v : (∑ j ∈ L,a j)<a (m+3) := by
        by_cases q : m=0
        · subst m
          rw [empty_sum h]
          exact pos p (by omega)
        exact lt_of_le_of_lt g (grows p (by omega) (by omega))
      exact ⟨by omega,by omega,v⟩
    obtain ⟨T,q,e⟩ := peel p h
    rw [show m-(k-1)=m+1-k by omega] at q
    obtain ⟨b,_,d⟩ := ih (m+1-k) (by omega) q
    have g := base_gain p (by omega : k<m+1)
    have v := base_gain p (by omega : k<m+2)
    rw [show m+1+1=m+2 by omega] at g
    rw [show m+2+1=m+3 by omega] at v
    rw [show m+1-k+1=m+2-k by omega] at b
    have u := grows p (by omega : 1≤m) (by omega : m<m+1)
    have z : ∑ j ∈ T,a j < a (m+1) := by
      by_cases r : k=2
      · subst k
        have y := two_sum p q
        rwa [show m+1-2+2=m+1 by omega] at y
      exact lt_of_lt_of_le d (mono p (by omega) (by omega))
    exact ⟨by omega,by omega,by omega⟩

theorem two_term (p : Source (band k 1) a) (hk : 2≤k) (h : Legal (band k 1) m L) :
    (∑ j ∈ L,a j) < a m + a (m+1) := (bounds p hk h).1

theorem early (p : Source (band k 1) a) (hk : 2≤k) (hn : k+2≤n)
    (h : Legal (band k 1) (n-2) L) :
    (∑ j ∈ L,a j) < a n + a (n-k) := by
  have g := (bounds p hk h).2.1 (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at g

end
end Lid
