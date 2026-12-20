import Weave
namespace Tangrams
open List Sum
variable {a b k s : ℕ} {α β : Type}

def LengthTest (k : ℕ) (passes : ℕ → Prop) (w : List α) :=
  ∀ x u y, w = x ++ u ++ y → HasCuts k u → passes u.length

def Spectrum (a k : ℕ) (passes : ℕ → Prop) :=
  ∀ N, ∃ w : List (Fin a), N ≤ w.length ∧ LengthTest k passes w

theorem exact_length {passes : ℕ → Prop} (h : Spectrum a k passes) (N : ℕ) :
    ∃ w : List (Fin a), w.length = N ∧ LengthTest k passes w := by
  obtain ⟨v,d,t⟩ := h N
  refine ⟨v.take N,by simp [min_eq_left d],?_⟩
  intro x u y e c
  apply t x u (y ++ v.drop N) _ c
  rw [← append_assoc,←e,take_append_drop]

theorem weave_free {u : List α} {v : List β} (d : u.length = v.length)
    (H : LengthTest k (· < s) u) (G : LengthTest k (s ≤ ·) v) : Free k (weave u v) := by
  intro x z y e c
  obtain ⟨l,r⟩ := recover d
  obtain ⟨g,f,w⟩ := equal_tracks e c
  rw [e,filterMap_append,filterMap_append] at l r
  have h := H _ _ _ l.symm f
  rw [g] at h
  exact h.not_ge (G _ _ _ r.symm w)

/-- The only inputs are avoidability on two complementary length ranges.
They are not used in the resolution of Problem 1. -/
theorem interleave (H : Spectrum a k (· < s)) (G : Spectrum b k (s ≤ ·)) :
    Admits (a+b) k := by
  intro N
  obtain ⟨u,d,h⟩ := exact_length H N
  obtain ⟨v,f,g⟩ := exact_length G N
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum])
  have t := d.trans f.symm
  refine ⟨(weave u v).map e,?_,(weave_free t h g).rename e⟩
  rw [length_map,two_tracks,(recover t).1,(recover t).2,d]
  omega

end Tangrams
