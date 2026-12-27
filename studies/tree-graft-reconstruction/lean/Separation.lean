import Certificates
import Mathlib.Data.Finset.Card

/-!
Pairwise lower demands admit a single greatest placement. Failure is
witnessed by at most five entries of the input.
-/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

structure Instance (X I V E : Type) where
  U : V → Profile X I
  src : E → V
  dst : E → V
  need : E → ℝ

variable (D : Instance X I V E)

def separated (P : V → Bud X) : Prop :=
  (∀ u, allowed T (D.U u) (P u)) ∧
    ∀ e, D.need e ≤ gap T (P (D.src e)) (P (D.dst e))

def conditions : Prop :=
  (∀ u i j, 0 ≤ slack T (D.U u) i j) ∧
  (∀ e i j k l, D.need e ≤ pairLimit T (D.U (D.src e)) (D.U (D.dst e)) i j k l)

theorem necessary {P : V → Bud X} (h : separated T D P) : conditions T D := by
  refine ⟨fun u i j => ?_, fun e i j k l => (h.2 e).trans ?_⟩
  · linarith [slack_bound T (D.U u) (h.1 u).2 i j, (h.1 u).1]
  · exact pair_bound T _ _ (h.1 (D.src e)).2 (h.1 (D.dst e)).2 i j k l

section
variable [Fintype I] [Nonempty I]

def greatest (v : V) := apex T (D.U v)

theorem reconstruct (h : conditions T D) : separated T D (greatest T D) := by
  refine ⟨fun u => ⟨(apex_nonneg T _).mpr (h.1 u), (apex_optimal T _).1⟩, ?_⟩
  exact fun e => (pair_test T _ _ _).mpr (h.2 e)

theorem separation_iff : (∃ P, separated T D P) ↔ conditions T D :=
  ⟨fun ⟨_,h⟩ => necessary _ _ h, fun h => ⟨_, reconstruct _ _ h⟩⟩

theorem greatest_iff : separated T D (greatest T D) ↔ ∃ P, separated T D P :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => reconstruct T D (necessary _ _ h)⟩

theorem covers_extensions {Y : Type} (S : Tree Y) (f : X → Y)
    (hf : ∀ a b, S.d (f a) (f b) = T.d a b) (P : V → Y)
    (hp : ∀ v, candidate S f (D.U v) (P v))
    (hd : ∀ e, D.need e ≤ S.d (P (D.src e)) (P (D.dst e))) :
    separated T D (greatest T D) :=
  ⟨fun v => ⟨extension_nonneg T S f hf _ _ (hp v), (apex_optimal T _).1⟩,
    fun e => (hd e).trans (extension_bound T S f hf _ _ _ _ (hp _) (hp _))⟩

end

abbrev Cell (V I E : Type) := (V × I) ⊕ E

def meets (P : V → Bud X) : Cell V I E → Prop
  | .inl (v,i) => reach T (P v) ((D.U v).site i) ≤ (D.U v).cap i
  | .inr e => D.need e ≤ gap T (P (D.src e)) (P (D.dst e))

def supports (S : Finset (Cell V I E)) : Prop :=
  ∃ P : V → Bud X, (∀ v, 0 ≤ (P v).h) ∧ ∀ c ∈ S, meets T D P c

theorem supports_of_separated (h : ∃ P, separated T D P) (S : Finset (Cell V I E)) :
    supports T D S := by
  obtain ⟨P, hp, hg⟩ := h
  refine ⟨P, fun v => (hp v).1, ?_⟩
  rintro (⟨u,i⟩ | e) _
  · exact (hp u).2 i
  · exact hg e

theorem two_suffice (p : Bud X) (U : Profile X I) (i j : I)
    (hh : 0 ≤ p.h) (hi : reach T p (U.site i) ≤ U.cap i)
    (hj : reach T p (U.site j) ≤ U.cap j) : 0 ≤ slack T U i j := by
  have ht := T.triangle (U.site i) p.z (U.site j)
  rw [T.symm (U.site i) p.z] at ht
  unfold reach at hi hj
  unfold slack
  linarith

theorem two_reach (p : Bud X) (U : Profile X I) (a : X) (i j : I)
    (hi : reach T p (U.site i) ≤ U.cap i)
    (hj : reach T p (U.site j) ≤ U.cap j) :
    reach T p a ≤ reachLimit T U a i j := by
  let F : Profile X I := ⟨U.site, fun k => max (U.cap k) (reach T p (U.site k))⟩
  have hh := reach_bound T F (show fits T F p from fun _ => le_max_right _ _) a i j
  unfold reachLimit at *
  simpa [F, max_eq_left hi, max_eq_left hj] using hh

theorem four_suffice (p q : Bud X) (U W : Profile X I) (i j k l : I)
    (hi : reach T p (U.site i) ≤ U.cap i)
    (hj : reach T p (U.site j) ≤ U.cap j)
    (hk : reach T q (W.site k) ≤ W.cap k)
    (hl : reach T q (W.site l) ≤ W.cap l) :
    gap T p q ≤ pairLimit T U W i j k l := by
  let F : Profile X I := ⟨U.site, fun a => max (U.cap a) (reach T p (U.site a))⟩
  let G : Profile X I := ⟨W.site, fun a => max (W.cap a) (reach T q (W.site a))⟩
  have hh := pair_bound T F G (show fits T F p from fun _ => le_max_right _ _)
    (show fits T G q from fun _ => le_max_right _ _) i j k l
  simpa [pairLimit, reachLimit, F, G, max_eq_left hi, max_eq_left hj,
    max_eq_left hk, max_eq_left hl] using hh

variable [Fintype I] [Nonempty I]

theorem five_cells : (∃ P, separated T D P) ↔
    ∀ S : Finset (Cell V I E), S.card ≤ 5 → supports T D S := by
  classical
  refine ⟨fun h S _ => supports_of_separated T D h S, fun h => (separation_iff T D).mpr ?_⟩
  constructor
  · intro u i j
    obtain ⟨P, hp, hs⟩ := h {.inl (u,i), .inl (u,j)} (by
      apply le_trans (Finset.card_insert_le _ _)
      simp)
    exact two_suffice T (P u) _ i j (hp u) (hs (.inl (u,i)) (by simp))
      (hs (.inl (u,j)) (by simp))
  · intro e i j k l
    let u := D.src e
    let v := D.dst e
    obtain ⟨P, _, hs⟩ := h {.inr e, .inl (u,i), .inl (u,j), .inl (v,k), .inl (v,l)} (by
      repeat' first | apply le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
      simp)
    exact le_trans (show D.need e ≤ gap T (P u) (P v) from hs (.inr e) (by simp))
      (four_suffice T _ _ _ _ i j k l (hs (.inl (u,i)) (by simp)) (hs (.inl (u,j)) (by simp))
        (hs (.inl (v,k)) (by simp)) (hs (.inl (v,l)) (by simp)))

end Graft
