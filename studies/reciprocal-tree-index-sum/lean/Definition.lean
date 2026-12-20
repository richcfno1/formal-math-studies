import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

theorem degreeTree {V : Type} [Fintype V] {G : SimpleGraph V} (p : G.Connected)
    (d : (∑ x, G.degree x)+2=2*Fintype.card V) : G.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨p,?_⟩
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card] at d
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

namespace Star

abbrev V (s : ℕ) := Option (Fin s)

def tree (s : ℕ) : SimpleGraph (V s) where
  Adj x y := (x=none ∧ y ≠ none) ∨ (y=none ∧ x ≠ none)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by simp⟩

variable {s : ℕ}

theorem edge (x : Fin s) : (tree s).Adj none (some x) := Or.inl ⟨rfl,by simp⟩

theorem center (s : ℕ) : (tree s).neighborFinset none=Finset.univ.image some := by
  ext (_|x) <;> rw [mem_neighborFinset] <;> simp [tree]

theorem leaf (x : Fin s) : (tree s).neighborFinset (some x)={none} := by
  ext (_|y) <;> rw [mem_neighborFinset] <;> simp [tree]

theorem centerD (s : ℕ) : (tree s).degree none=s := by
  rw [← card_neighborFinset_eq_degree,center,Finset.card_image_of_injective _ (Option.some_injective _)]
  simp

theorem leafD (x : Fin s) : (tree s).degree (some x)=1 := by
  rw [← card_neighborFinset_eq_degree,leaf,Finset.card_singleton]

theorem connected (s : ℕ) : (tree s).Connected := by
  refine ((tree s).connected_iff_exists_forall_reachable).mpr ⟨none,?_⟩
  rintro (_|x)
  · exact .rfl
  exact (edge x).reachable

theorem isTree (s : ℕ) : (tree s).IsTree := by
  refine degreeTree (connected s) ?_
  rw [Fintype.sum_option]
  simp [V,centerD,leafD]
  omega

end Star

abbrev Weight := ℝ → ℝ → ℝ

def Sym (f : Weight) := ∀ x y, f x y = f y x

def Admissible (f : Weight) := Sym f ∧ ∀ x y, 1 ≤ x → 1 ≤ y → 0 < f x y

def ti {V : Type} [Fintype V] (f : Weight) (G : SimpleGraph V) : ℝ :=
  (∑ x, ∑ y ∈ G.neighborFinset x, f (G.degree x) (G.degree y)) / 2

def recip (f : Weight) : Weight := fun x y => 1 / f x y

def total {V : Type} [Fintype V] (f : Weight) (G : SimpleGraph V) : ℝ :=
  ti f G + ti (recip f) G

abbrev star (n : ℕ) := Star.tree (n-1)

def Premise (f : Weight) (n : ℕ) := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → G.IsTree →
      (ti f (pathGraph n) ≤ ti f G ∧ ti f G ≤ ti f (star n)) ∧
      (ti (recip f) (star n) ≤ ti (recip f) G ∧ ti (recip f) G ≤ ti (recip f) (pathGraph n))

def Conclusion (f : Weight) (n : ℕ) := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → G.IsTree →
      total f (pathGraph n) ≤ total f G ∧ total f G ≤ total f (star n)

def Conjecture := ∀ (f : Weight), Admissible f → ∀ n, Premise f n → Conclusion f n

def frac (u : ℝ) := u/(1+u)

def F (x y : ℝ) :=
  1 + ((x-1)+(y-1)+2*(x-1)*(y-1)-frac (x-1)*frac (y-1))/10

theorem sym : Sym F := by
  intro x y
  unfold F
  ring

theorem Sym.reciprocal {f : Weight} (h : Sym f) : Sym (recip f) := by
  intro x y
  rw [recip,recip,h x y]

theorem starValue {f : Weight} (h : Sym f) (s : ℕ) :
    ti f (Star.tree s) = s*f (s:ℝ) 1 := by
  unfold ti
  rw [Fintype.sum_option,Star.center,Finset.sum_image ((Option.some_injective _).injOn)]
  simp [Star.leaf,Star.centerD,Star.leafD,h 1 s]

theorem starCount (n : ℕ) (h : 1 ≤ n) : Fintype.card (Star.V (n-1)) = n := by
  simp [Star.V]
  omega

end
end Gao
