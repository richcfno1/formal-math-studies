import Separation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
Exact weighted cost to restore joint feasibility. The score of a lower
demand takes a minimum over four ways of satisfying a four-point bound.
-/

noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

structure Weights (V I E : Type) where
  up : V → I → ℝ
  down : E → ℝ
  up_pos : ∀ v i, 0 < up v i
  down_nonneg : ∀ e, 0 ≤ down e

variable (D : Instance X I V E) (w : Weights V I E)

def relaxed (r : ℝ) : Instance X I V E where
  U v := ⟨(D.U v).site, fun i => (D.U v).cap i + r*w.up v i⟩
  src := D.src
  dst := D.dst
  need e := D.need e - r*w.down e

def priced (r : ℝ) : Prop := 0 ≤ r ∧ ∃ P, separated T (relaxed D w r) P

def initial (v : V) (i j : I) : ℝ :=
  -slack T (D.U v) i j / (w.up v i + w.up v j)

def optionPrice (e : E) (i j k l : I) :=
  let u := D.src e
  let v := D.dst e
  let A := D.U u
  let B := D.U v
  (D.need e + T.d (A.site i) (A.site j) + T.d (B.site k) (B.site l)
    - A.cap i - B.cap k - T.d (B.site l) (A.site j)) /
    (w.up u i + w.up v k + w.down e)

def demandPrice (e : E) (i j k l : I) :=
  min (min (optionPrice T D w e i j k l) (optionPrice T D w e i j l k))
    (min (optionPrice T D w e j i k l) (optionPrice T D w e j i l k))

theorem initial_iff (v : V) (i j : I) (r : ℝ) :
    initial T D w v i j ≤ r ↔ 0 ≤ slack T ((relaxed D w r).U v) i j := by
  unfold initial
  rw [div_le_iff₀ (add_pos (w.up_pos v i) (w.up_pos v j))]
  simp only [slack, relaxed]
  constructor <;> intro h <;> linarith

theorem option_iff (e : E) (i j k l : I) (r : ℝ) :
    optionPrice T D w e i j k l ≤ r ↔
      let F := relaxed D w r
      let A := F.U (D.src e)
      let B := F.U (D.dst e)
      F.need e + T.d (A.site i) (A.site j) - A.cap i + T.d (B.site k) (B.site l)
        ≤ B.cap k + T.d (B.site l) (A.site j) := by
  simp only [optionPrice, relaxed]
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (add_pos (w.up_pos _ _) (w.up_pos _ _))
    (w.down_nonneg _))]
  constructor <;> intro h <;> linarith

theorem demand_iff (e : E) (i j k l : I) (r : ℝ) :
    demandPrice T D w e i j k l ≤ r ↔
      (relaxed D w r).need e ≤
        pairLimit T ((relaxed D w r).U (D.src e)) ((relaxed D w r).U (D.dst e)) i j k l := by
  let F := relaxed D w r
  let A := F.U (D.src e)
  let B := F.U (D.dst e)
  have swapA := T.symm (A.site j) (A.site i)
  have swapB := T.symm (B.site l) (B.site k)
  simp only [demandPrice, min_le_iff, option_iff, pairLimit, reachLimit,
    le_sub_iff_add_le, le_max_iff, ← sub_le_iff_le_add']
  simp only [A, B, F] at swapA swapB
  rw [swapA, swapB]

abbrev Ticket (V I E : Type) :=
  Option ((V × I × I) ⊕ (E × I × I × I × I))

def score : Ticket V I E → ℝ
  | none => 0
  | some (.inl (v,i,j)) => initial T D w v i j
  | some (.inr (e,i,j,k,l)) => demandPrice T D w e i j k l

variable [Fintype I] [Nonempty I]

theorem score_test (r : ℝ) :
    priced T D w r ↔ ∀ c, score T D w c ≤ r := by
  rw [priced, separation_iff]
  constructor
  · rintro ⟨h, hu, hd⟩ (_ | (⟨v,i,j⟩ | ⟨e,i,j,k,l⟩))
    · exact h
    · exact (initial_iff _ _ _ _ _ _ _).mpr (hu v i j)
    · exact (demand_iff _ _ _ _ _ _ _ _ _).mpr (hd e i j k l)
  · intro h
    exact ⟨h none,
      fun v i j => (initial_iff _ _ _ _ _ _ _).mp (h (some (.inl (v,i,j)))),
      fun e i j k l => (demand_iff _ _ _ _ _ _ _ _ _).mp (h (some (.inr (e,i,j,k,l))))⟩

variable [Fintype V] [Fintype E]

def price := Finset.univ.sup' Finset.univ_nonempty (score T D w)

theorem price_iff (r : ℝ) : priced T D w r ↔ price T D w ≤ r := by
  rw [score_test, price, Finset.sup'_le_iff]
  simp

theorem minimax :
    priced T D w (price T D w) ∧ (∃ c, price T D w = score T D w c) ∧
    ∀ r, priced T D w r → price T D w ≤ r := by
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score T D w)
  exact ⟨(price_iff T D w _).mpr le_rfl, ⟨c, hc⟩, fun r => (price_iff T D w r).mp⟩

end Graft

end

/-! A fixed subsystem of five cells preserves the optimum at every budget. -/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

open scoped Classical

variable (D : Instance X I V E) (w : Weights V I E)

def footprint : Ticket V I E → Finset (Cell V I E)
  | some (.inr (e,i,j,k,l)) =>
    {.inr e, .inl (D.src e,i), .inl (D.src e,j), .inl (D.dst e,k), .inl (D.dst e,l)}
  | none => ∅
  | some (.inl (u,i,j)) => {.inl (u,i), .inl (u,j)}

theorem footprint_size (c : Ticket V I E) : (footprint D c).card ≤ 5 := by
  rcases c with _ | (⟨u,i,j⟩ | ⟨e,i,j,k,l⟩)
  · exact Nat.zero_le _
  · change ({Sum.inl (u,i), Sum.inl (u,j)} : Finset (Cell V I E)).card ≤ 5
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  · rw [footprint]
    repeat' first | apply le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
    simp

theorem footprint_score {r : ℝ} (hr : 0 ≤ r) (c : Ticket V I E)
    (h : supports T (relaxed D w r) (footprint D c)) : score T D w c ≤ r := by
  obtain ⟨P, hp, hs⟩ := h
  rcases c with _ | (⟨u,i,j⟩ | ⟨e,i,j,k,l⟩)
  · exact hr
  · rw [score, initial_iff]
    exact two_suffice T (P u) _ i j (hp u)
      (hs (.inl (u,i)) (by simp [footprint]))
      (hs (.inl (u,j)) (by simp [footprint]))
  · rw [score, demand_iff]
    refine le_trans (show (relaxed D w r).need e ≤ gap T (P (D.src e)) (P (D.dst e)) from
      hs (.inr e) (by simp [footprint])) ?_
    exact four_suffice T _ _ _ _ i j k l
      (hs (.inl (D.src e,i)) (by simp [footprint])) (hs (.inl (D.src e,j)) (by simp [footprint]))
      (hs (.inl (D.dst e,k)) (by simp [footprint])) (hs (.inl (D.dst e,l)) (by simp [footprint]))

variable [Fintype I] [Nonempty I] [Fintype E] [Fintype V]

theorem exact_subsystem : ∃ S : Finset (Cell V I E), S.card ≤ 5 ∧
    ∀ r : ℝ, 0 ≤ r → (supports T (relaxed D w r) S ↔ priced T D w r) := by
  obtain ⟨c, hc⟩ := (minimax T D w).2.1
  refine ⟨footprint D c, footprint_size D c, fun r hr => ⟨?_, ?_⟩⟩
  · intro h
    rw [price_iff, hc]
    exact footprint_score T D w hr c h
  · exact fun h => supports_of_separated T _ h.2 _

end Graft
