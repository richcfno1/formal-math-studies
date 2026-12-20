import Bound

namespace Nullity.Family

open SimpleGraph
open scoped Classical

abbrev V (q : ℕ) := Fin q × Bool × Option Bool

def graph (q : ℕ) : SimpleGraph (V q) where
  Adj
    | (i,a,none),(j,b,none) => (i,a) ≠ (j,b)
    | (i,a,none),(j,b,some _) => i=j ∧ a=b
    | (i,a,some _),(j,b,none) => i=j ∧ a=b
    | (i,a,some _),(j,b,some _) => i=j ∧ a ≠ b
  symm := ⟨by rintro ⟨i,a,_|u⟩ ⟨j,b,_|v⟩ h <;> simp [eq_comm] at * <;> grind⟩
  loopless := ⟨by rintro ⟨i,a,_|u⟩ <;> simp⟩

variable {q : ℕ}

abbrev core (i : Fin q) (a : Bool) : V q := (i,a,none)
abbrev outerV (i : Fin q) (a u : Bool) : V q := (i,a,some u)

theorem order (q : ℕ) : Fintype.card (V q)=6*q := by
  simp [V]
  omega

theorem reach (i j : Fin q) (a b : Bool) : (graph q).Reachable (core i a) (core j b) := by
  by_cases e : (i,a)=(j,b)
  · cases Prod.mk.inj e with
    | intro p r => subst j b; exact .rfl
  exact (show (graph q).Adj (core i a) (core j b) from e).reachable

theorem connected (h : 1 ≤ q) : (graph q).Connected := by
  let i : Fin q := ⟨0,h⟩
  refine ((graph q).connected_iff_exists_forall_reachable).mpr ⟨core i true,?_⟩
  rintro ⟨j,b,_|u⟩
  · exact reach _ _ _ _
  have a : (graph q).Adj (core j b) (outerV j b u) := ⟨rfl,rfl⟩
  exact (reach _ _ _ _).trans a.reachable

def centers (q : ℕ) := Finset.univ.image (fun a : Fin q × Bool => core a.1 a.2)

theorem size (q : ℕ) : (centers q).card=2*q := by
  rw [centers,Finset.card_image_of_injective]
  · simp [mul_comm]
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  simpa [core] using e

theorem central (q : ℕ) : (graph q).IsClique (centers q) := by
  intro v a w b n
  obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨⟨j,y⟩,_,rfl⟩ := Finset.mem_image.mp b
  simpa [graph,core] using n

def paint (q : ℕ) : (graph q).Coloring (Fin q × Bool) where
  toFun
    | (i,a,none) => (i,a)
    | (i,a,some _) => (i,!a)
  map_rel' := by
    rintro ⟨i,a,_|u⟩ ⟨j,b,_|v⟩ h
    all_goals
      change _ ≠ _
      cases a <;> cases b <;> simp [graph] at * <;> grind

theorem clique (q : ℕ) : (graph q).cliqueNum=2*q := by
  obtain ⟨C,h,l⟩ := (graph q).exists_isNClique_cliqueNum
  have a := h.card_le_of_coloring (paint q)
  have b := (central q).card_le_cliqueNum
  rw [size] at b
  simp [l] at a
  omega

theorem easyDom (q : ℕ) : Dominates (graph q) (centers q) := by
  rintro ⟨i,a,_|u⟩
  · exact Or.inl (Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩)
  exact Or.inr ⟨core i a,Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩,rfl,rfl⟩

end Nullity.Family
