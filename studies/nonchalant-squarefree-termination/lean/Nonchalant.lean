import Sites

namespace Nonchalant
open List

/-- Ternary starting words of arbitrarily high internal potential for which
the prescribed algorithm stops after a specified number of steps. -/
theorem stopping_family (m : Nat) :
    ∃ w : Word, w.length=245*m+98 ∧ SF w ∧ AtLeast (Internal w) m ∧
      Stops m w ∧ ¬InfiniteRun w := by
  obtain ⟨u,rfl,h⟩ := source m
  exact ⟨seed u,seed_size _,seed_free h,seed_many h,finite_seed h,(finite_seed h).finite⟩

/-- Grytczuk, Kordulewski and Pawlik, JIS 24 (2021), Conjecture 11. -/
theorem refute11 : ¬Conjecture11 := by
  intro c
  obtain ⟨w,_,s,g,_,n⟩ := stopping_family 3
  exact n (c w s g)

/-- For each length n there is a ternary squarefree word with at least
floor((n+157)/245) distinct internal squarefree extensions. -/
theorem all_lengths (n : Nat) :
    ∃ w : Word, w.length=n ∧ SF w ∧ AtLeast (Internal w) ((n+157)/245) := by
  obtain ⟨u,l,s⟩ := source ((n+157)/245)
  have hi : n≤(seed u).length := by rw [seed_size];omega
  exact ⟨(seed u).take n,by rw [length_take,Nat.min_eq_left hi],
    (seed_free s).part (take_prefix _ _).isInfix,prefix_many s (by omega) (by omega) hi⟩

/-- The same family also gives the positive linear lower bound from Conjecture 10. -/
theorem prove10 : Conjecture10 := by
  refine ⟨1,332,88,by decide,by decide,?_⟩
  intro n h
  obtain ⟨w,l,s,vs,d,t,f⟩ := all_lengths n
  refine ⟨w,(n+157)/245,l,s,⟨vs,d,t,?_⟩,by omega⟩
  intro v a
  obtain ⟨p,b,_,_,g,e⟩ := f v a
  exact ⟨p,b,g,e⟩
end Nonchalant
