import Landau
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sort

namespace Score
noncomputable section
open Finset
open scoped Classical

abbrev Game (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 2)
structure Tournament (n : ℕ) where
  winner : Game n → Fin n
  plays : ∀ e, winner e ∈ e.val

def Tournament.wins {n : ℕ} (T : Tournament n) (i : Fin n) :=
  (univ.filter (fun e => T.winner e = i)).card

def Tournament.strong {n : ℕ} (T : Tournament n) :=
  ∀ U : Finset (Fin n), 0 < U.card → U.card < n →
    ∃ e : Game n, T.winner e ∈ U ∧ ¬ e.val ⊆ U

def inside {n : ℕ} (U : Finset (Fin n)) : Finset (Game n) :=
  univ.filter (fun e => e.val ⊆ U)

theorem games (n : ℕ) : Fintype.card (Game n) = n.choose 2 := by
  simp [Game]

theorem inside_count {n : ℕ} (U : Finset (Fin n)) :
    (inside U).card = U.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e h
    exact mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(mem_powersetCard.mp e.property).2⟩
  · intro a _ b _ e
    exact Subtype.ext e
  · intro e h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    exact ⟨⟨e,mem_powersetCard.mpr ⟨subset_univ _,c⟩⟩,mem_filter.mpr ⟨mem_univ _,sub⟩,rfl⟩

theorem score_sum {n : ℕ} (T : Tournament n) : ∑ i, T.wins i = n.choose 2 := by
  unfold Tournament.wins
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem cut {n : ℕ} (T : Tournament n) (U : Finset (Fin n)) :
    U.card.choose 2 ≤ ∑ i ∈ U, T.wins i ∧
      (U.card.choose 2 < ∑ i ∈ U, T.wins i ↔
        ∃ e : Game n, T.winner e ∈ U ∧ ¬ e.val ⊆ U) := by
  let a := univ.filter (fun e => T.winner e ∈ U)
  have h : inside U ⊆ a := fun e he =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2 (T.plays e)⟩
  unfold Tournament.wins
  rw [sum_card_fiberwise_eq_card_filter,← inside_count]
  refine ⟨card_le_card h,?_⟩
  have v : (inside U).card < a.card ↔ inside U ⊂ a :=
    ⟨fun p => ⟨h,fun g => p.not_ge (card_le_card g)⟩,card_lt_card⟩
  rw [v,ssubset_iff_of_subset h]
  simp [inside,a]

abbrev Slot {n : ℕ} (d : Fin n → ℕ) := Σ i : Fin n, Fin (d i)

theorem slot_count {n : ℕ} (d : Fin n → ℕ) (U : Finset (Fin n)) :
    (univ.filter (fun t : Slot d => t.1 ∈ U)).card = ∑ i ∈ U, d i := by
  rw [card_filter,Fintype.sum_sigma]
  calc
    _ = ∑ i : Fin n, if i ∈ U then d i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ U <;> simp [h]
    _ = _ := by rw [← sum_filter];simp

theorem realize {n : ℕ} (d : Fin n → ℕ)
    (total : ∑ i, d i = n.choose 2)
    (enough : ∀ U : Finset (Fin n), U.card.choose 2 ≤ ∑ i ∈ U, d i) :
    ∃ T : Tournament n, ∀ i, T.wins i = d i := by
  classical
  let r : Game n → Slot d → Prop := fun e t => t.1 ∈ e.1
  have hall : ∀ E : Finset (Game n), E.card ≤ (univ.filter (fun t => ∃ e ∈ E, r e t)).card := by
    intro E
    let U := E.biUnion (fun e => e.val)
    have h : E ⊆ inside U := by
      intro e p
      exact mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem _ p⟩
    calc
      _ ≤ (inside U).card := card_le_card h
      _ = U.card.choose 2 := inside_count U
      _ ≤ _ := enough U
      _ = _ := by rw [← slot_count];simp [U,r]
  obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp [Slot,Fintype.card_sigma,total]⟩
  let T : Tournament n := ⟨fun e => (f e).1,hr⟩
  refine ⟨T,fun i => ?_⟩
  have q : (univ.filter (fun t : Slot d => t.1 ∈ ({i} : Finset (Fin n)))).card = d i := by
    rw [slot_count,sum_singleton]
  rw [← q]
  refine card_bij (fun e _ => f e) ?_ (fun _ _ _ _ h => hf h) ?_
  · intro e p
    exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr (mem_filter.mp p).2⟩
  · intro t p
    obtain ⟨e,rfl⟩ := bij.2 t
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (mem_filter.mp p).2⟩,rfl⟩

end
end Score
