import Pentagon

/-! Saturate the support while retaining triangle-freeness. -/

namespace OddCut

open Finset
open scoped Classical

variable {V : Type} {R : V → V → Prop}

/-- Symmetric support with no triangles, including repeated vertices. -/
def Free (R : V → V → Prop) : Prop :=
  (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y → R y z → R x z → False

def Bip (R : V → V → Prop) : Prop := ∃ b : V → Bool, ∀ x y, R x y → b x ≠ b y

def Saturated (R : V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → ¬R x y → ∃ z, R x z ∧ R y z

def Frame (R : V → V → Prop) (c : I → V) : Prop :=
  ∀ i j, Near i j → R (c i) (c j)

theorem Free.loop (h : Free R) (x : V) : ¬ R x x := fun e => h.2 x x x e e e

theorem Free.insert (h : Free R) {a b : V} (hn : a ≠ b)
    (hc : ¬∃ z, R a z ∧ R b z) :
    Free (fun x y => R x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have sym := h.1
  have tri := h.2
  have irr := h.loop
  push Not at hc
  constructor
  · rintro x y (e | e | e)
    · exact Or.inl (sym _ _ e)
    · exact Or.inr (Or.inr e.symm)
    · exact Or.inr (Or.inl e.symm)
  · intro x y z
    grind

theorem complete_support [Fintype V] (h : Free R) :
    ∃ S, Free S ∧ (∀ x y, R x y → S x y) ∧ Saturated S := by
  let family := univ.filter fun S : V → V → Prop => Free S ∧ ∀ x y, R x y → S x y
  let arcs (S : V → V → Prop) := univ.filter fun p : V × V => S p.1 p.2
  have hmem (S) : S ∈ family ↔ Free S ∧ ∀ x y, R x y → S x y := by simp [family]
  have hne : family.Nonempty := ⟨R, (hmem _).mpr ⟨h, fun _ _ e => e⟩⟩
  obtain ⟨S, hs, hmax⟩ := exists_max_image family (fun S => (arcs S).card) hne
  obtain ⟨hsf, he⟩ := (hmem S).mp hs
  refine ⟨S, hsf, he, fun x y hxy hnot => ?_⟩
  by_contra hno
  let T (a b : V) := S a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  have ht : T ∈ family :=
    (hmem _).mpr ⟨hsf.insert hxy hno, fun a b e => Or.inl (he a b e)⟩
  apply (not_lt.mpr (hmax _ ht))
  apply card_lt_card
  constructor
  · intro p hp
    simp only [arcs, mem_filter, mem_univ, true_and] at hp ⊢
    exact Or.inl hp
  · intro hh
    have hx := hh (show (x,y) ∈ arcs T by simp [arcs,T])
    exact hnot (by simpa [arcs] using hx)

/-- A nonbipartite saturated support has a five-cycle. If the complement
of a neighborhood were independent, it would form one side of a cut. -/
theorem saturated_frame (h : Free R) (hb : ¬ Bip R) (hs : Saturated R) :
    ∃ c, Frame R c := by
  have hne : Nonempty V := by
    by_contra he
    exact hb ⟨fun _ => false, fun x => (he ⟨x⟩).elim⟩
  obtain ⟨r⟩ := hne
  have pair : ∃ x y, R x y ∧ ¬R r x ∧ ¬R r y := by
    by_contra! hn
    apply hb
    refine ⟨fun x => decide (R r x), ?_⟩
    intro x y hxy
    by_cases hx : R r x
    · have hy : ¬ R r y := h.2 r x y hx hxy
      simp [hx, hy]
    · simp [hx, hn x y hxy hx]
  obtain ⟨x,y,hxy,hx,hy⟩ := pair
  have hrx : r ≠ x := fun e => hy (e.symm ▸ hxy)
  have hry : r ≠ y := fun e => hx (e.symm ▸ h.1 x y hxy)
  obtain ⟨s,hrs,hxs⟩ := hs _ _ hrx hx
  obtain ⟨t,hrt,hyt⟩ := hs _ _ hry hy
  let c : I → V := ![r,s,x,y,t]
  have step (i : I) : R (c i) (c (nx i)) := by
    fin_cases i
    · exact hrs
    · exact h.1 _ _ hxs
    · exact hxy
    · exact hyt
    · exact h.1 _ _ hrt
  refine ⟨c, fun i j hij => ?_⟩
  rcases hij with rfl | rfl
  · exact step i
  · simpa using h.1 _ _ (step (pv i))

end OddCut
