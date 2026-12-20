import Sparse

namespace Detect
namespace Graph

open Finset

variable {V : Type} [DecidableEq V]

def Report (actual received : Finset V) : Prop :=
  received ⊆ actual ∧ (actual \ received).card ≤ 1

def Reliable (G : Graph V) (S : Finset V) : Prop :=
  (∀ x R, Report (G.seen S x) R → R.Nonempty) ∧
    ∀ x y R, Report (G.seen S x) R → Report (G.seen S y) R → x=y

theorem overlap {A B R : Finset V} (a : Report A R) (b : Report B R) :
    (A \ B).card ≤ 1 :=
  (card_le_card (show A \ B ⊆ A \ R by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨u,fun m => v (b.1 m)⟩)).trans a.2

theorem shared_report {A B : Finset V} (h : (A \ B).card ≤ 1) : Report A (A ∩ B) := by
  refine ⟨inter_subset_left,le_trans (card_le_card ?_) h⟩
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨m,fun e => n (mem_inter.mpr ⟨m,e⟩)⟩

theorem reports_iff {G : Graph V} {S : Finset V} : G.Reliable S ↔ G.DET S := by
  constructor
  · intro r
    constructor
    · intro x
      by_contra! b
      have e : Report (G.seen S x) ∅ := ⟨empty_subset _,by simpa using Nat.le_of_lt_succ b⟩
      exact not_nonempty_empty (r.1 x ∅ e)
    · intro x y ne
      by_contra! p
      have h := shared_report (Nat.le_of_lt_succ p.1)
      have k := shared_report (Nat.le_of_lt_succ p.2)
      rw [inter_comm] at k
      exact ne (r.2 x y _ h k)
  · intro d
    constructor
    · intro x R hx
      by_contra bad
      have k := hx.2
      rw [not_nonempty_iff_eq_empty.mp bad,sdiff_empty] at k
      have := d.1 x
      omega
    · intro x y R a b
      by_contra ne
      rcases d.2 ne with p|p
      · exact not_lt.mpr (overlap a b) p
      · exact not_lt.mpr (overlap b a) p

end Graph
end Detect
