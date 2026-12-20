import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Scatter

open Finset
open scoped Classical

/-- The reflexive closure of adjacency determines a finite simple graph. -/
structure Graph (V : Type) where
  near : V → V → Prop
  refl : ∀ v, near v v
  symm : ∀ {v w}, near v w → near w v

namespace Graph

variable {V : Type} (G : Graph V)

def adj (x y : V) := x ≠ y ∧ G.near x y

inductive Reach (T : Finset V) : V → V → Prop
  | stay {x} : x ∈ T → Reach T x x
  | step {x y z} : Reach T x y → G.near y z → z ∈ T → Reach T x z

variable {G} {T U R : Finset V} {x y z : V}

theorem Reach.ends (h : G.Reach T x y) : x ∈ T ∧ y ∈ T := by
  induction h with
  | stay e => exact ⟨e,e⟩
  | step _ _ e ih => exact ⟨ih.1,e⟩

theorem Reach.edge (a : x ∈ T) (b : y ∈ T) (n : G.near x y) : G.Reach T x y :=
  .step (.stay a) n b

theorem Reach.trans (a : G.Reach T x y) (b : G.Reach T y z) : G.Reach T x z := by
  induction b with
  | stay => exact a
  | step _ n e ih => exact .step ih n e

theorem Reach.symm (h : G.Reach T x y) : G.Reach T y x := by
  induction h with
  | stay e => exact .stay e
  | step p n e ih => exact (Reach.edge e p.ends.2 (G.symm n)).trans ih

theorem Reach.mono (h : G.Reach T x y) (sub : T ⊆ U) : G.Reach U x y := by
  induction h with
  | stay e => exact .stay (sub e)
  | step _ n e ih => exact .step ih n (sub e)

variable (G)

def Cluster (T : Finset V) : Prop := ∀ ⦃x y⦄, G.Reach T x y → G.near x y
def Clique (T : Finset V) : Prop := ∀ x ∈ T, ∀ y ∈ T, G.near x y
def Connected (T : Finset V) : Prop := ∀ x ∈ T, ∀ y ∈ T, G.Reach T x y
def Cut (T : Finset V) : Prop := T.Nonempty ∧ (¬G.Connected T ∨ G.Clique T)
def Admissible (T : Finset V) : Prop := T.Nonempty ∧ G.Cluster T

/-- A packing contains at most one vertex from each component. -/
structure Pack (T R : Finset V) : Prop where
  sub : R ⊆ T
  sep : ∀ ⦃x y⦄, x ∈ R → y ∈ R → G.Reach T x y → x = y

variable {G}

theorem Admissible.cut (h : G.Admissible T) : G.Cut T := by
  refine ⟨h.1,or_iff_not_imp_left.mpr ?_⟩
  intro con x hx y hy
  exact h.2 ((not_not.mp con) x hx y hy)

theorem Pack.insert (s : G.Pack T R) (a : x ∈ T)
    (sep : ∀ y ∈ R, ¬G.Reach T x y) : G.Pack T (insert x R) := by
  refine ⟨insert_subset a s.sub,?_⟩
  intro y z hy hz path
  rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
  · rfl
  · exact (sep _ v path).elim
  · exact (sep _ u path.symm).elim
  · exact s.sep u v path

theorem Pack.cover (p : G.Pack T R) (h : ∀ S, G.Pack T S → S.card ≤ R.card) :
    ∀ x ∈ T, ∃ y ∈ R, G.Reach T x y := by
  intro x hx
  by_contra! ne
  have q := h _ (p.insert hx ne)
  rw [card_insert_of_notMem (fun mx => ne x mx (.stay hx))] at q
  omega

theorem packMax (G : Graph V) (T : Finset V) :
    ∃ R, G.Pack T R ∧ ∀ S, G.Pack T S → S.card ≤ R.card := by
  let P := T.powerset.filter (G.Pack T)
  have a : (∅ : Finset V) ∈ P := by simp [P,Pack.mk (G:=G) (empty_subset T)
    (by intro x y hx; simp at hx)]
  obtain ⟨R,b,h⟩ := exists_max_image P card ⟨_,a⟩
  exact ⟨R,(mem_filter.mp b).2,fun S s => h S (mem_filter.mpr ⟨mem_powerset.mpr s.sub,s⟩)⟩

variable (G)

noncomputable def reps (T : Finset V) := (G.packMax T).choose
noncomputable def cc (T : Finset V) := (G.reps T).card

theorem reps_pack (T : Finset V) : G.Pack T (G.reps T) := (G.packMax T).choose_spec.1

theorem representatives (T : Finset V) : ∀ x ∈ T, ∃ y ∈ G.reps T, G.Reach T x y :=
  (G.reps_pack T).cover (G.packMax T).choose_spec.2

variable {G}
theorem Pack.le (p : G.Pack T R) : R.card ≤ G.cc T := (G.packMax T).choose_spec.2 _ p

variable (G)

noncomputable def remain (T S : Finset V) := T.filter (fun x => ∀ y ∈ S, ¬ G.near y x)

theorem mem_remain (T S : Finset V) (x : V) :
    x ∈ G.remain T S ↔ x ∈ T ∧ ∀ y ∈ S, ¬G.near y x := mem_filter

theorem remain_sub (T S : Finset V) : G.remain T S ⊆ T := filter_subset _ _

theorem remain_union (T A B : Finset V) :
    G.remain T (A ∪ B) = G.remain (G.remain T A) B := by
  ext v
  simp only [mem_remain,mem_union]
  grind

end Graph
end Scatter
