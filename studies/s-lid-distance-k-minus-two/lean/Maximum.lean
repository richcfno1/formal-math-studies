import Recurrence

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem attained (p : Source (band k 2) a) (hk : 8≤k) (m : ℕ) :
    ∃ L, Legal (band k 2) m L ∧ (∑ i ∈ L,a i)=chain k m ∧ (1≤m → m∈L) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases t : m=0
    · subst m
      exact ⟨∅,by simp [Legal,chain]⟩
    obtain ⟨L,h,e,u⟩ := ih (m-(k-2)) (by omega)
    have b : m∉L := by intro g;have := h.1 _ g;omega
    refine ⟨insert m L,add_last h (by omega) ?_,?_,fun _ => mem_insert_self _ _⟩
    · intro i hi
      have := h.1 i hi
      rw [band_mem]
      by_cases j : i=m-(k-2)
      · omega
      have := gap h hi (u (by omega)) (by omega)
      omega
    rw [sum_insert b,unroll (by omega),formula p hk (by omega : 1≤m),e]

theorem strict_chain (p : Source (band k 2) a) (hk : 8≤k) (h : m<n) :
    chain k m<chain k n := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases t : m=0
    · subst m
      rw [chain,unroll (by omega : 3≤k) n,← formula p hk (by omega : 1≤n)]
      have := pos p (by omega : 1≤n)
      omega
    have u := grows p (by omega : 1≤m) h
    rw [formula p hk (by omega : 1≤m),formula p hk (by omega : 1≤n)] at u
    rw [unroll (by omega : 3≤k) m,unroll (by omega : 3≤k) n]
    by_cases z : m-(k-2)=n-(k-2)
    · rw [z]
      omega
    have := ih (n-(k-2)) (by omega) (by omega : m-(k-2)<n-(k-2))
    omega

theorem maximum_unique (p : Source (band k 2) a) (hk : 8≤k) (m : ℕ) :
    ∃! L, Legal (band k 2) m L ∧ (∑ i ∈ L,a i)=chain k m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨L,h,e,u⟩ := attained p hk m
    refine ⟨L,⟨h,e⟩,?_⟩
    rintro T ⟨v,w⟩
    by_cases t : m=0
    · ext j
      constructor
      · intro f;have := v.1 _ f;omega
      intro f;have := h.1 _ f;omega
    have b : m∈T := by
      by_contra z
      have := dominates p (by omega) (down v z) (fun _ q _ => formula p hk q)
      have := strict_chain p hk (by omega : m-1<m)
      omega
    have z := u (by omega)
    rw [unroll (by omega),← formula p hk (by omega : 1≤m)] at e w
    have g := sum_erase_add L a z
    have j := sum_erase_add T a b
    have y := (ih (m-(k-2)) (by omega)).unique
      (show Legal _ _ (T.erase m) ∧ _ from ⟨drop v b,by omega⟩)
      (show Legal _ _ (L.erase m) ∧ _ from ⟨drop h z,by omega⟩)
    exact (insert_erase b).symm.trans ((congrArg (insert m) y).trans (insert_erase z))

end
end Lid
