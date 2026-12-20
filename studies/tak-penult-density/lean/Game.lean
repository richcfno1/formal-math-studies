import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Penults
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {V : Type}

structure Board (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  rim : Finset V
  opp : V → V → Prop
  ends : ∀ {a b}, opp a b → a ∈ rim ∧ b ∈ rim

variable {G : Board V} {S T U : Finset V} {a b c : V}

inductive Path (G : Board V) (T : Finset V) (a : V) : V → Prop where
  | start (h : a ∈ T) : Path G T a a
  | step {b c : V} (p : Path G T a b) (e : G.adj b c) (h : c ∈ T) : Path G T a c

def Win (G : Board V) (T : Finset V) := ∃ a b, G.opp a b ∧ Path G T a b
variable [DecidableEq V]

def Move (G : Board V) (T U : Finset V) :=
  ¬Win G T ∧ ∃ x ∉ T, U = insert x T
def Terminal (G : Board V) (T : Finset V) := ¬∃ U, Move G T U
def Ult (G : Board V) (T : Finset V) :=
  ¬Terminal G T ∧ ∃ U, Move G T U ∧ Terminal G U
def Penult (G : Board V) (T : Finset V) :=
  ¬Terminal G T ∧ ∀ U, Move G T U → Ult G U
def Safe (G : Board V) (T : Finset V) :=
  ¬Win G T ∧ ∀ x, ¬Win G (insert x T)

omit [DecidableEq V] in
theorem Path.left (h : Path G T a b) : a ∈ T := by
  induction h with
  | start e => exact e
  | step _ _ _ ih => exact ih
omit [DecidableEq V] in
theorem Path.right (h : Path G T a b) : b ∈ T := by
  cases h with
  | start e => exact e
  | step _ _ e => exact e
omit [DecidableEq V] in
theorem Path.join (p : Path G T a b) (q : Path G T b c) : Path G T a c := by
  induction q with
  | start => exact p
  | step _ e h ih => exact ih.step e h
omit [DecidableEq V] in
theorem Path.reverse (p : Path G T a b) : Path G T b a := by
  induction p with
  | start e => exact .start e
  | step q e h ih => exact ((Path.start h).step (G.symm e) q.right).join ih

variable [Fintype V]

theorem terminal_iff (full : Win G univ) : Terminal G T ↔ Win G T := by
  constructor
  · intro ht
    by_contra h
    have f : T=univ := eq_univ_iff_forall.mpr fun x => by
      by_contra hx
      exact ht ⟨_,h,x,hx,rfl⟩
    exact h (f.symm ▸ full)
  · rintro h ⟨_,m⟩
    exact m.1 h

theorem Penult.safe (p : Penult G T) (full : Win G univ) : Safe G T := by
  have q := mt (terminal_iff full).mpr p.1
  refine ⟨q,fun x => ?_⟩
  by_cases h : x∈T
  · rwa [insert_eq_of_mem h]
  exact mt (terminal_iff full).mpr (p.2 _ ⟨q,x,h,rfl⟩).1

theorem Penult.reply (p : Penult G T) (full : Win G univ) (hx : a∉T) :
    ∃ b, b∉insert a T ∧ Win G (insert b (insert a T)) := by
  obtain ⟨U,⟨_,b,hb,rfl⟩,e⟩ := (p.2 _ ⟨(p.safe full).1,a,hx,rfl⟩).2
  exact ⟨b,hb,(terminal_iff full).mp e⟩

theorem extend (full : Win G univ) (h : Safe G S) : ∃ T, S⊆T ∧ Penult G T := by
  let A := univ.filter (fun T : Finset V => S⊆T ∧ Safe G T)
  have hS : S ∈ A := mem_filter.mpr ⟨mem_univ _,Subset.rfl,h⟩
  obtain ⟨T,m,mx⟩ := exists_max_image A card ⟨S,hS⟩
  obtain ⟨_,e,g⟩ := mem_filter.mp m
  refine ⟨T,e,mt (terminal_iff full).mp g.1,?_⟩
  rintro U ⟨_,a,ha,rfl⟩
  have u := g.2 a
  refine ⟨mt (terminal_iff full).mp u,?_⟩
  by_contra f
  have unsafeNext : Safe G (insert a T) := by
    refine ⟨u,fun b hb => ?_⟩
    by_cases t : b ∈ insert a T
    · rw [insert_eq_of_mem t] at hb
      exact u hb
    exact f ⟨_,⟨u,b,t,rfl⟩,(terminal_iff full).mpr hb⟩
  have bound := mx (insert a T) (mem_filter.mpr ⟨mem_univ _,
    e.trans (subset_insert _ _),unsafeNext⟩)
  rw [card_insert_of_notMem ha] at bound
  omega

end
end Penults
