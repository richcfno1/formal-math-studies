import HeavyDefs

/-! # A register with one active source or several -/

namespace Amplify

open Finset

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- One source leaves its marker blank. Only the bits of this source can vary. -/
def token (m : ℕ) (i : I) (u : Finset (Fin m)) : Finset (Register I m) :=
  univ.filter fun a =>
    (match a with
    | none => true
    | some (k, none) => decide (k ≠ i)
    | some (k, some v) => decide (k ≠ i ∨ v ∈ u) : Bool) = true

theorem token_inj (m : ℕ) (i : I) : Function.Injective (token m i) := by
  intro u v he
  ext a
  have h := congrArg (fun s => some (i, some a) ∈ s) he
  simpa [token] using h

theorem token_join (m : ℕ) (i : I) (u v : Finset (Fin m)) :
    token m i u ∪ token m i v = token m i (u ∪ v) := by
  ext a
  rcases a with _ | ⟨k, _ | b⟩
  · simp [token]
  · simp [token]
  · by_cases h : k = i <;> simp [token, h]

theorem token_complete (m : ℕ) {i k : I} (hne : i ≠ k) (u v : Finset (Fin m)) :
    token m i u ∪ token m k v = univ := by
  apply eq_univ_of_forall
  intro a
  rcases a with _ | ⟨j, _ | b⟩
  · simp [token]
  · by_cases h : j = i <;> simp [token, h, hne]
  · by_cases h : j = i <;> simp [token, h, hne]

/-- Each channel is empty, records a single source, or is full. -/
def channel (m : ℕ) (T : Finset I) : Finset (Finset (Register I m)) :=
  if h : T.card = 1 then univ.image (token m (card_eq_one.mp h).choose)
  else if T = ∅ then {∅} else {univ}

theorem channel_empty (m : ℕ) :
    channel m (∅ : Finset I) = {∅} := by simp [channel]

theorem channel_one (m : ℕ) (i : I) :
    channel m {i} = univ.image (token m i) := by
  rw [channel, dite_eq_left (card_singleton i)]
  have he := (card_eq_one.mp (card_singleton i)).choose_spec
  rw [← singleton_inj.mp he]

theorem channel_many (m : ℕ) {T : Finset I} (h : 1 < T.card) :
    channel m T = {univ} := by
  rw [channel, dite_eq_right (ne_of_gt h), ite_eq_right (card_pos.mp (by omega : 0 < T.card)).ne_empty]

theorem channel_card (m : ℕ) (T : Finset I) :
    (channel m T).card = if T.card = 1 then 2 ^ m else 1 := by
  by_cases ht : T.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ht
    rw [channel_one, card_image_of_injective _ (token_inj m i), card_univ,
      Fintype.card_finset, Fintype.card_fin, ite_eq_left ht]
  · rw [channel, dite_eq_right ht, ite_eq_right ht]
    split <;> exact card_singleton _

theorem channel_join (m : ℕ) {T U : Finset I} {x y : Finset (Register I m)}
    (hx : x ∈ channel m T) (hy : y ∈ channel m U) :
    x ∪ y ∈ channel m (T ∪ U) := by
  by_cases hT : T = ∅
  · subst T
    rw [channel_empty, mem_singleton] at hx
    rwa [hx, empty_union, empty_union]
  by_cases hU : U = ∅
  · subst U
    rw [channel_empty, mem_singleton] at hy
    rwa [hy, union_empty, union_empty]
  have ht : 0 < T.card := card_pos.mpr (ne_empty_iff_nonempty.mp hT)
  have hu : 0 < U.card := card_pos.mpr (ne_empty_iff_nonempty.mp hU)
  by_cases hm : 1 < T.card
  · rw [channel_many m hm, mem_singleton] at hx
    rw [hx, union_eq_left.mpr (subset_univ _), channel_many m (hm.trans_le (card_le_card subset_union_left)),
      mem_singleton]
  by_cases hn : 1 < U.card
  · rw [channel_many m hn, mem_singleton] at hy
    rw [hy, union_eq_right.mpr (subset_univ _), channel_many m (hn.trans_le (card_le_card subset_union_right)),
      mem_singleton]
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  obtain ⟨k, rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  rw [channel_one] at hx hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  by_cases hi : i = k
  · subst k
    rw [union_self, channel_one, token_join]
    exact mem_image_of_mem _ (mem_univ _)
  · have hc : 1 < ({i} ∪ {k} : Finset I).card :=
      one_lt_card.mpr ⟨i, by simp, k, by simp, hi⟩
    rw [channel_many m hc, token_complete m hi, mem_singleton]

def heavy (S : I → Finset J) (m : ℕ) (T : Finset I) :
    Finset (J → Finset (Register I m)) :=
  Fintype.piFinset fun j => channel m (T.filter fun i => j ∈ S i)

theorem heavy_card (S : I → Finset J) (m : ℕ) (T : Finset I) :
    (heavy S m T).card = 2 ^ (m * (singles S T).card) := by
  rw [heavy, Fintype.card_piFinset, pow_mul, singles, ← prod_const]
  simp only [channel_card, prod_filter]

theorem heavy_join (S : I → Finset J) (m : ℕ) {T U : Finset I} {x y}
    (hx : x ∈ heavy S m T) (hy : y ∈ heavy S m U) :
    (fun j => x j ∪ y j) ∈ heavy S m (T ∪ U) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  rw [filter_union]
  exact channel_join m (Fintype.mem_piFinset.mp hx j) (Fintype.mem_piFinset.mp hy j)

theorem heavy_token (S : I → Finset J) (m : ℕ) {i : I} {x}
    (hx : x ∈ heavy S m {i}) {j : J} (hj : j ∈ S i) :
    ∃ u, x j = token m i u := by
  have h := Fintype.mem_piFinset.mp hx j
  rw [filter_singleton, ite_eq_left hj, channel_one] at h
  obtain ⟨u, _, hu⟩ := mem_image.mp h
  exact ⟨u, hu.symm⟩

theorem heavy_hit (S : I → Finset J) (m : ℕ) {i : I} {x}
    (hx : x ∈ heavy S m {i}) (j : J) : (x j).Nonempty ↔ j ∈ S i := by
  by_cases hj : j ∈ S i
  · obtain ⟨u, hu⟩ := heavy_token S m hx hj
    rw [hu]
    exact iff_of_true ⟨none, by simp [token]⟩ hj
  · have h := Fintype.mem_piFinset.mp hx j
    rw [filter_singleton, ite_eq_right hj, channel_empty, mem_singleton] at h
    simp [h, hj]

theorem heavy_disjoint (S : I → Finset J) (m : ℕ) {i k : I} (hne : i ≠ k)
    (hi : (S i).Nonempty) : Disjoint (heavy S m {i}) (heavy S m {k}) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, hj⟩ := hi
  have hjk := (heavy_hit S m hy j).mp ((heavy_hit S m hx j).mpr hj)
  obtain ⟨u, hu⟩ := heavy_token S m hx hj
  obtain ⟨v, hv⟩ := heavy_token S m hy hjk
  have hm : some (i, none) ∈ x j := by rw [hv]; simp [token, hne]
  rw [hu] at hm
  simp [token] at hm

end
end Amplify
