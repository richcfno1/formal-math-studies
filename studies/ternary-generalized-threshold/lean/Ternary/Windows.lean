import Ternary.Fork

namespace Ternary

def Match (w : Word) (x y r : Nat) := ∀ i < r, w (x+i) = w (y+i)

/-- No factor in the prefix of length 27000*l exceeds 1 + 1/D at any period ≥ l. -/
def Safe (w : Word) (l D : Nat) :=
  ∀ x y r : Nat, x+l ≤ y → y+r ≤ 27000*l → y < x + D*r → ¬ Match w x y r

def Digram (w : Word) (x : Nat) (e : Pair) :=
  ∃ i < 27000, w (x+i) = e.1 ∧ w (x+i+1) = e.2

/-- An occurrence records both the individual digrams and the linked trigram. -/
structure Has (w : Word) (x : Nat) (s : Fork) : Prop where
  hits : ∀ e ∈ s.edges, Digram w x e
  tri : ∃ i < 27000, w (x+i) = s.a ∧ w (x+i+1) = s.b ∧ w (x+i+2) = s.d

private theorem extract {w : Word} {x i j : Nat} (hi : i < 26999) (hj : j < 26999)
    (eq : w (x+i) = w (x+j)) (bc : w (x+i+1) ≠ w (x+j+1))
    (ab : w (x+i) ≠ w (x+i+1)) : ∃ s, Has w x s := by
  refine ⟨⟨w (x+i),w (x+i+1),w (x+j+1),w (x+i+2),ab,bc⟩,?_,i,by omega,rfl,rfl,rfl⟩
  intro e he
  simp only [Fork.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨i,by omega,rfl,rfl⟩
  · exact ⟨j,by omega,eq.symm,rfl⟩
  · exact ⟨i+1,by omega,by rw [← Nat.add_assoc],by rw [← Nat.add_assoc]⟩

/-- A window without a fork is read by iterating a ternary function. -/
theorem deterministic {w : Word} {x : Nat} (hn : ¬ ∃ s, Has w x s) :
    ∃ f : Letter → Letter, ∀ i < 26999, w (x+i+1) = f (w (x+i)) := by
  have unique : ∀ i < 26999, ∀ j < 26999, w (x+i) = w (x+j) →
      w (x+i+1) = w (x+j+1) := by
    intro i hi j hj eq
    apply Classical.byContradiction
    intro bc
    by_cases ab : w (x+i) = w (x+i+1)
    · have ac : w (x+j) ≠ w (x+j+1) := fun h => bc (ab.symm.trans (eq.trans h))
      exact hn (extract hj hi eq.symm (Ne.symm bc) ac)
    · exact hn (extract hi hj eq bc ab)
  have exist : ∀ a : Letter, ∃ b : Letter, ∀ i < 26999, w (x+i) = a → w (x+i+1) = b := by
    intro a
    by_cases hs : ∃ j < 26999, w (x+j) = a
    · obtain ⟨j,hj,eq⟩ := hs
      exact ⟨w (x+j+1), fun i hi he => unique i hi j hj (he.trans eq.symm)⟩
    · exact ⟨a,fun i hi he => False.elim (hs ⟨i,hi,he⟩)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp exist
  exact ⟨f,fun i hi => hf _ i hi rfl⟩

theorem deterministicMatch {w : Word} {x y : Nat} {f g : Letter → Letter}
    (hf : ∀ i < 26999, w (x+i+1) = f (w (x+i)))
    (hg : ∀ i < 26999, w (y+i+1) = g (w (y+i)))
    (eq : pack (w x) (f 0) (f 1) (f 2) = pack (w y) (g 0) (g 1) (g 2)) :
    Match w x y 27000 := by
  obtain ⟨init,h0,h1,h2⟩ := unpack eq
  have he : f = g := by
    funext a
    have : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ z : Letter, z = 0 ∨ z = 1 ∨ z = 2) a
    rcases this with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  subst g
  intro i hi
  induction i with
  | zero => exact init
  | succ i ih =>
    change w (x+i+1) = w (y+i+1)
    rw [hf i (by omega),hg i (by omega), ih (by omega)]

theorem edgeExclusion {w : Word} {x y l D : Nat} {s t : Fork}
    (safe : Safe w l D) (hx : Has w x s) (hy : Has w y t)
    (lo : x + l + 27000 ≤ y) (hi : y + 27000 ≤ x + 2*D)
    (bound : y+27002 ≤ 27000*l) : s.Separate t := by
  intro a ha b hb eq
  subst b
  obtain ⟨i,hi',h1,h2⟩ := hx.hits a ha
  obtain ⟨j,hj,h3,h4⟩ := hy.hits a hb
  apply safe (x+i) (y+j) 2 (by omega) (by omega) (by omega)
  intro k hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact h1.trans h3.symm
  · exact h2.trans h4.symm

theorem tripleExclusion {w : Word} {x y l D : Nat} {s t : Fork}
    (safe : Safe w l D) (hx : Has w x s) (hy : Has w y t)
    (lo : x + l + 27000 ≤ y) (hi : y + 27000 ≤ x + 3*D)
    (bound : y+27002 ≤ 27000*l)
    (eq : s.a = t.a ∧ s.b = t.b ∧ s.d = t.d) : False := by
  obtain ⟨i,hi',h1,h2,h3⟩ := hx.tri
  obtain ⟨j,hj,h4,h5,h6⟩ := hy.tri
  apply safe (x+i) (y+j) 3 (by omega) (by omega) (by omega)
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h1.trans (eq.1.trans h4.symm)
  · exact h2.trans (eq.2.1.trans h5.symm)
  · exact h3.trans (eq.2.2.trans h6.symm)

end Ternary
