import Model

/-! # Coordinate slices of events in a finite cube -/

namespace Trigger
open Finset

variable {α : Type} [LinearOrder α]

def lowerEvent (E : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  E.filter fun s => i ∉ s

def upperEvent (E : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  (E.filter fun s => i ∈ s).image fun s => s.erase i

theorem in_lowerEvent {E : Finset (Finset α)} {i : α} {s : Finset α} :
    s ∈ lowerEvent E i ↔ s ∈ E ∧ i ∉ s := mem_filter

theorem in_upperEvent {E : Finset (Finset α)} {i : α} {s : Finset α} :
    s ∈ upperEvent E i ↔ insert i s ∈ E ∧ i ∉ s := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    obtain ⟨he, hi⟩ := mem_filter.mp ht
    exact ⟨by rwa [insert_erase hi], notMem_erase _ _⟩
  · rintro ⟨h, hi⟩
    exact mem_image.mpr ⟨insert i s, mem_filter.mpr ⟨h, mem_insert_self _ _⟩, erase_insert hi⟩

theorem slice_erase_inj (E : Finset (Finset α)) (i : α) :
    Set.InjOn (fun s : Finset α => s.erase i) ↑(E.filter fun s => i ∈ s) := by
  intro s hs t ht he
  have hi : i ∈ s := (mem_filter.mp hs).2
  have hj : i ∈ t := (mem_filter.mp ht).2
  exact (insert_erase hi).symm.trans ((congrArg (insert i) he).trans (insert_erase hj))

theorem upperEvent_card (E : Finset (Finset α)) (i : α) :
    (upperEvent E i).card = (E.filter fun s => i ∈ s).card :=
  card_image_of_injOn (slice_erase_inj E i)

theorem event_card_split (E : Finset (Finset α)) (i : α) :
    E.card = (lowerEvent E i).card + (upperEvent E i).card := by
  rw [upperEvent_card, add_comm]
  exact (card_filter_add_card_filter_not (s := E) (fun s => i ∈ s)).symm

theorem event_sum_split (E : Finset (Finset α)) (i : α) (f : Finset α → ℝ) :
    ∑ s ∈ E, f s =
    (∑ s ∈ lowerEvent E i, f s) + ∑ s ∈ upperEvent E i, f (insert i s) := by
  rw [upperEvent, sum_image (slice_erase_inj E i), add_comm,
    ← sum_filter_add_sum_filter_not E (fun s => i ∈ s) f]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [insert_erase (mem_filter.mp hs).2]

theorem cube_card_split {V : Finset α} {i : α} (hi : i ∈ V) :
    V.powerset.card = 2 * (V.erase i).powerset.card := by
  rw [card_powerset, card_powerset, ← pow_succ', card_erase_add_one hi]

/-- Two distinct upper slices can overlap on at most one quarter of the cube. -/
theorem joint_upper_bound {V : Finset α} {E : Finset (Finset α)}
    (hs : E ⊆ V.powerset) (i j : α) (hne : i ≠ j) :
    (upperEvent E i).card + (upperEvent E j).card ≤
      E.card + ((V.erase i).erase j).powerset.card := by
  let S := E.filter fun s => i ∈ s
  let T := E.filter fun s => j ∈ s
  have hu : S ∪ T ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  have hrec : ∀ s ∈ S ∩ T, insert i (insert j ((s.erase i).erase j)) = s := by
    intro s h
    obtain ⟨h₁, h₂⟩ := mem_inter.mp h
    have hi : i ∈ s := (mem_filter.mp h₁).2
    have hj : j ∈ s := (mem_filter.mp h₂).2
    rw [insert_erase (mem_erase.mpr ⟨hne.symm, hj⟩), insert_erase hi]
  have hcap : (S ∩ T).card ≤ ((V.erase i).erase j).powerset.card := by
    refine card_le_card_of_injOn (fun s => (s.erase i).erase j) ?_ ?_
    · intro s h
      have h₁ : s ∈ S := (mem_inter.mp h).1
      have he : s ∈ E := (mem_filter.mp h₁).1
      exact mem_powerset.mpr (erase_subset_erase _ (erase_subset_erase _ (mem_powerset.mp (hs he))))
    · intro s h t k he
      exact (hrec s h).symm.trans
        ((congrArg (fun z : Finset α => insert i (insert j z)) he).trans (hrec t k))
  rw [upperEvent_card, upperEvent_card, ← card_union_add_card_inter S T]
  exact Nat.add_le_add (card_le_card hu) hcap

/-- At least one coordinate has upper and lower counts differing by at most
half the size of a slice. -/
theorem small_gap {V : Finset α} {E : Finset (Finset α)}
    (hs : E ⊆ V.powerset) (hv : 1 < V.card) :
    ∃ i ∈ V, 2 * (upperEvent E i).card ≤
      2 * (lowerEvent E i).card + (V.erase i).powerset.card := by
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp hv
  have hcap := joint_upper_bound hs i j hne
  have h₁ := cube_card_split hi
  have h₂ := cube_card_split hj
  have h₃ := cube_card_split (mem_erase.mpr ⟨hne.symm, hj⟩ : j ∈ V.erase i)
  have h₄ := event_card_split E i
  have h₅ := event_card_split E j
  rcases le_total (upperEvent E i).card (upperEvent E j).card with h | h
  · exact ⟨i, hi, by omega⟩
  · exact ⟨j, hj, by omega⟩

end Trigger
