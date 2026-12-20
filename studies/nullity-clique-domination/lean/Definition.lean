import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Nullity

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

noncomputable def matrix (G : SimpleGraph V) := G.adjMatrix ℝ

noncomputable def eta (G : SimpleGraph V) :=
  Module.finrank ℝ (LinearMap.ker (matrix G).mulVecLin)

def Dominates (G : SimpleGraph V) (S : Finset V) :=
  ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y

theorem possible (G : SimpleGraph V) : ∃ m, ∃ S, Dominates G S ∧ S.card=m :=
  ⟨_,Finset.univ,fun _ => Or.inl (Finset.mem_univ _),rfl⟩

noncomputable def gamma (G : SimpleGraph V) := Nat.find (possible G)

theorem best (G : SimpleGraph V) : ∃ S, Dominates G S ∧ S.card=gamma G :=
  Nat.find_spec (possible G)

theorem domBound {S : Finset V} (h : Dominates G S) : gamma G ≤ S.card :=
  Nat.find_min' (possible G) ⟨S,h,rfl⟩

def Conjectured := ∀ (U : Type) [Fintype U] (H : SimpleGraph U), H.Connected →
    eta H + H.cliqueNum + gamma H ≤ Fintype.card U+2

omit [Fintype V] in
theorem entry (G : SimpleGraph V) (x y : V) :
    matrix G x y = if G.Adj x y then 1 else 0 := G.adjMatrix_apply _ _

omit [Fintype V] in
theorem sym (G : SimpleGraph V) (x y : V) : matrix G x y=matrix G y x := by
  rw [entry,entry,adj_comm]

theorem rankNull (G : SimpleGraph V) : (matrix G).rank + eta G = Fintype.card V := by
  rw [eta,← Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

theorem column (G : SimpleGraph V) (v : V) : (matrix G).col v ∈
    LinearMap.range (matrix G).mulVecLin := by
  refine ⟨Pi.single v 1,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single]
  simp

theorem columns {X : Type} [Fintype X] (v : X → V)
    (p : LinearIndependent ℝ (fun i => (matrix G).col (v i))) :
    Fintype.card X ≤ (matrix G).rank := by
  let D := LinearMap.range (matrix G).mulVecLin
  let f (i : X) : D := ⟨_,column G (v i)⟩
  have t : LinearIndependent ℝ f := LinearIndependent.of_comp D.subtype p
  rw [← Matrix.finrank_range_mulVecLin]
  exact t.fintype_card_le_finrank

end Nullity
