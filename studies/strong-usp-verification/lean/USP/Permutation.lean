import USP.Puzzle

namespace SUSP
open Family

variable {R C : Type}

theorem paired {a b c : Prop} : good a b c ↔ ¬ exactlyTwo a b c := by
  unfold good exactlyTwo
  tauto

/-- The three permutations of the published definition give a perfect matching.
All three coverage conditions and all three uniqueness conditions are explicit. -/
theorem alt_iff_perms (E : Edges R) :
    HasAlt E ↔ ∃ f g h : Equiv.Perm R, ¬ (f = g ∧ g = h) ∧ ∀ i, E (f i) (g i) (h i) := by
  classical
  constructor
  · rintro ⟨M,H,x,y,z,hxyz,hnot⟩
    choose g h hg using H.coverX
    have bg : Function.Bijective g := by
      constructor
      · intro a b hab
        have hga := hg a
        rw [hab] at hga
        exact (H.uniqY hga (hg b)).1
      · intro a
        obtain ⟨i,j,hi⟩ := H.coverY a
        exact ⟨i,(H.uniqX (hg i) hi).1⟩
    have bh : Function.Bijective h := by
      constructor
      · intro a b hab
        have hha := hg a
        rw [hab] at hha
        exact (H.uniqZ hha (hg b)).1
      · intro a
        obtain ⟨i,j,hi⟩ := H.coverZ a
        exact ⟨i,(H.uniqX (hg i) hi).2⟩
    refine ⟨Equiv.refl R, Equiv.ofBijective g bg, Equiv.ofBijective h bh, ?_,
      fun i => H.sub (hg i)⟩
    rintro ⟨h1,h2⟩
    obtain ⟨hy,hz⟩ := H.uniqX (hg x) hxyz
    exact hnot ⟨(Equiv.congr_fun h1 x).trans hy,
      hy.symm.trans ((Equiv.congr_fun h2 x).trans hz)⟩
  · rintro ⟨f,g,h,hn,hE⟩
    let M : Edges R := fun x y z => ∃ i, f i = x ∧ g i = y ∧ h i = z
    refine ⟨M, ?_, ?_⟩
    · constructor
      · rintro _ _ _ ⟨i,rfl,rfl,rfl⟩
        exact hE i
      · intro x
        obtain ⟨i,rfl⟩ := f.surjective x
        exact ⟨_,_,i,rfl,rfl,rfl⟩
      · intro y
        obtain ⟨i,rfl⟩ := g.surjective y
        exact ⟨_,_,i,rfl,rfl,rfl⟩
      · intro z
        obtain ⟨i,rfl⟩ := h.surjective z
        exact ⟨_,_,i,rfl,rfl,rfl⟩
      · rintro _ _ _ _ _ ⟨i,rfl,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
        obtain rfl := f.injective hj
        exact ⟨rfl,rfl⟩
      · rintro _ _ _ _ _ ⟨i,rfl,rfl,rfl⟩ ⟨j,rfl,hj,rfl⟩
        obtain rfl := g.injective hj
        exact ⟨rfl,rfl⟩
      · rintro _ _ _ _ _ ⟨i,rfl,rfl,rfl⟩ ⟨j,rfl,rfl,hj⟩
        obtain rfl := h.injective hj
        exact ⟨rfl,rfl⟩
    · by_contra! he
      have hall (i : R) := he (f i) (g i) (h i) ⟨i,rfl,rfl,rfl⟩
      exact hn ⟨Equiv.ext (fun i => (hall i).1), Equiv.ext (fun i => (hall i).2)⟩

theorem strong_iff (p : R → C → Family) : Strong p ↔ ¬ HasAlt (survives p) := by
  rw [alt_iff_perms]
  unfold Strong survives
  simp only [paired]
  constructor
  · intro h
    rintro ⟨f,g,k,hn,he⟩
    rcases h f g k with h1 | ⟨i,v,h2⟩
    · exact hn h1
    · exact he i v h2
  · intro h f g k
    by_cases he : f = g ∧ g = k
    · exact .inl he
    right
    by_contra hn
    exact h ⟨f,g,k,he,fun i v h' => hn ⟨i,v,h'⟩⟩

end SUSP
