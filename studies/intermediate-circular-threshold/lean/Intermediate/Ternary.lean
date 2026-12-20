import Intermediate.TernaryLong
import Intermediate.TernarySeeds

/-!
# The intermediate ternary threshold

For every length n ≥ 23 the circular word has no exponent above 7/4.
The two substitutions come from Currie, Mol and Rampersad, Section 3.
The proof here uses alignment and a short-arc estimate, with between
zero and eighteen long blocks. All finite checks are kernel reductions.
-/
namespace Ternary

theorem decompose (n : Nat) (hn : 832 ≤ n) :
    ∃ m z, Size m z ∧ m < n ∧ n = total m z := by
  let z := (5*n)%19
  let m := (n-4*z)/19
  refine ⟨m,z,⟨by omega,by omega⟩,by omega,?_⟩
  unfold total
  omega

theorem construct (n : Nat) (hn : 23 ≤ n) : ∃ w, Good n w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 832
    · exact Seeds.seeds n hn h
    obtain ⟨m,z,s,lt,eq⟩ := decompose n (by omega)
    obtain ⟨w,hw⟩ := ih m lt (by have := s.big;omega)
    rw [eq]
    exact ⟨_,preserve s hw⟩

end Ternary

namespace Intermediate.Ternary

theorem upper_at (m : Nat) (hm : 23 ≤ m) :
    ∃ w : Nat → Fin 3, (∀ i, w (i+m)=w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → w (i+j)=w (i+p+j)) → 4*r ≤ 7*p := by
  obtain ⟨w,hw⟩ := _root_.Ternary.construct m hm
  refine ⟨w,hw.per,?_⟩
  intro i r p hr hp _ eq
  apply Nat.le_of_not_lt
  intro bad
  apply hw.safe i p hp (by omega)
  intro j hj
  exact eq j (by omega)

theorem upper :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → ∃ w : Nat → Fin 3, (∀ i, w (i+m)=w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → w (i+j)=w (i+p+j)) → 4*r ≤ 7*p :=
  ⟨23, upper_at⟩

end Intermediate.Ternary
