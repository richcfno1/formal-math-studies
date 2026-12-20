import Directive

namespace SixN

theorem unique {d t u v : Stream} {l r : Nat → Nat}
    (a : Directed u d t l) (b : Directed v d t r) : u=v := by
  have step (k : Nat) : l k=r k ∧ ∀ i<l k, u i=v i := by
    induction k with
    | zero => rw [a.1,b.1]; exact ⟨rfl,fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨x,ca⟩ := a.2 k
      obtain ⟨y,cb⟩ := b.2 k
      rw [←ih.1] at y cb
      apply ca.unique cb
      intro i hi
      by_cases e : i=l k
      · rw [e,x,y]
      exact ih.2 i (by omega)
  funext i
  exact (step (i+1)).2 _ (a.grows _)

theorem exact_definition (u : Stream) :
    Generalized u ↔ ∃ d t, u=generated d t := by
  constructor
  · rintro ⟨d,t,l,a⟩
    exact ⟨d,t,unique a (construction _ _)⟩
  · rintro ⟨d,t,rfl⟩
    exact ⟨d,t,_,construction _ _⟩

/-- The directive bi-sequence is unconstrained. -/
theorem journal (letters flips : Stream) (n : Nat) (hn : 0<n) :
    complexity (generated letters flips) n < 6*n :=
  six_n ((exact_definition _).mpr ⟨letters,flips,rfl⟩) hn

theorem improved (letters flips : Stream) (n : Nat) (hn : 0<n) :
    complexity (generated letters flips) n + 2 ≤ 6*n :=
  stronger ((exact_definition _).mpr ⟨letters,flips,rfl⟩) hn

end SixN
