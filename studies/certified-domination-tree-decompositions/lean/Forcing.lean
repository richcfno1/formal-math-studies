import Leaves

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

theorem forced (ht : 1 ≤ t) {K : SimpleGraph (Node t r)} {D : Finset (Node t r)}
    (sub : K ≤ family t r) (h : pairing K D) :
    forest t r ≤ K ∧ D = marks t r := by
  have psel (i : Fin t) := leaf_support (leaf_lifts sub h (atQ i)) (pairing_cert h)
  have ssel (i : Fin r) := leaf_support (leaf_lifts sub h (atU i)) (pairing_cert h)
  have pf (i : Fin t) := two_force (atP i) sub h (psel i)
  have no : o ∉ D := (pf ⟨0,ht⟩).2.2.1
  have nb (i : Fin r) : b i ∉ D := fun e => (two_force (atB i) sub h e).2.2.2 (ssel i)
  have asel (i : Fin r) : a i ∈ D := by
    by_contra ne
    obtain ⟨w,hw,e⟩ := h.1 _ ne
    rcases (atA i).2.2.2 _ (sub e) with eq|eq
    · exact no (eq ▸ hw)
    · exact nb i (eq ▸ hw)
  have af (i : Fin r) := two_force (atA i) sub h (asel i)
  have keep {x y : Node t r} (e : child x y ∧ retained x) : K.Adj x y := by
    obtain ⟨⟨n,rfl⟩,ret⟩ := e
    cases x with
    | o => exact (n rfl).elim
    | p i => exact (pf i).1
    | q i => exact (pf i).2.1.symm
    | a i => exact (af i).1
    | b i => exact (af i).2.1.symm
    | s _ => exact ret.elim
    | u i => exact (leaf_lifts sub h (atU i)).1
    | v i => exact (leaf_lifts sub h (atV i)).1
  refine ⟨fun _ _ e => e.elim keep (fun z => (keep z).symm), ?_⟩
  ext x
  have nq (i : Fin t) := leaf_out (leaf_lifts sub h (atQ i)) h
  have nu (i : Fin r) := leaf_out (leaf_lifts sub h (atU i)) h
  have nv (i : Fin r) := leaf_out (leaf_lifts sub h (atV i)) h
  cases x <;> simp [red,no,psel,nq,asel,nb,ssel,nu,nv]

theorem unique_decomposition (ht : 1 ≤ t) (K : SimpleGraph (Node t r)) :
    decomposition (family t r) K ↔ K = forest t r := by
  have dd : dd2 (forest t r) := ⟨_, red_pair ht r⟩
  constructor
  · rintro ⟨sub,_,⟨_,h⟩,minimal⟩
    have le := (forced ht sub h).1
    exact le_antisymm (minimal _ le dd) le
  intro e
  subst K
  refine ⟨subforest t r, spanning t r, dd, ?_⟩
  rintro L sl ⟨_,hl⟩
  exact (forced ht (sl.trans (subforest t r)) hl).1

end Certified
