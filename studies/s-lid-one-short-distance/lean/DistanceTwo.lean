import Gap

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem two_distance (h : Legal (band 2 1) m L) (e : m ∈ L) (p : 3≤m) :
    m-2 ∉ L := by
  intro g
  have := gap h g e (by omega)
  omega

theorem two_sum (p : Source (band 2 1) a) (h : Legal (band 2 1) m L) :
    ∑ j ∈ L, a j < a (m+2) := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases t : m=0
    · subst m
      rw [empty_sum h]
      exact pos p (by omega)
    by_cases t' : m=1
    · exact lt_of_le_of_lt (short p h (by omega)) (grows p (by omega) (by omega))
    have g := base_gain p (show 2<m+1 by omega)
    rw [show m+1-2=m-1 by omega,show m+1+1=m+2 by omega] at g
    by_cases b : m=2
    · obtain ⟨T,q,e⟩ := peel p h
      have r := short p q (by omega)
      rw [show m-(2-1)=m-1 by omega] at r
      have := grows p (by omega : 1≤m) (by omega : m<m+1)
      omega
    by_cases e : m ∈ L
    case neg =>
      exact lt_of_lt_of_le (ih (m-1) (by omega) (down h e))
        (mono p (by omega) (by omega))
    have ne := two_distance h e (by omega)
    have s := drop h e
    have w := base_gain p (show 2<m by omega)
    rw [← sum_erase_add _ _ e]
    by_cases v : m-1 ∈ L.erase m
    · have q := drop s v
      have r : Legal (band 2 1) (m-4) ((L.erase m).erase (m-1)) := by
        apply restrict q (Subset.refl _)
        intro i hi
        have f := (q.1 _ hi)
        have z : i ∈ L := mem_of_mem_erase (mem_of_mem_erase hi)
        have nz : i≠m-2 := by rintro rfl; contradiction
        have u := gap h z (mem_of_mem_erase v) (by omega)
        omega
      have lt : ∑ j ∈ (L.erase m).erase (m-1), a j < a (m-2) := by
        by_cases t : m=3
        · rw [show m-4=0 by omega] at r
          rw [empty_sum r]
          exact pos p (by omega)
        have t := ih _ (show m-4<m by omega) r
        rwa [show m-4+2=m-2 by omega] at t
      rw [← sum_erase_add _ _ v]
      omega
    have q := down s v
    have r := down q (show m-1-1 ∉ L.erase m from
      fun u => ne (show m-2 ∈ L from by rw [show m-2=m-1-1 by omega]; exact mem_of_mem_erase u))
    have z := ih _ (by omega : m-1-1-1<m) r
    rw [show m-1-1-1+2=m-1 by omega] at z
    omega

end
end Lid
