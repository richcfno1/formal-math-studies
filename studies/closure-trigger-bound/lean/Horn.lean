import Model
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting safe deletions for a monotone rule on the Boolean cube -/

namespace Trigger
open Finset

variable {α : Type} [DecidableEq α]

def holes (A : Finset α → Finset α) (Z : Finset α) : Finset α := A Z \ Z

def safe (A : Finset α → Finset α) (Z : Finset α) : Finset α :=
  Z.filter fun k => A (Z.erase k) ⊆ Z

variable [Fintype α]

def models (A : Finset α → Finset α) : Finset (Finset α) :=
  univ.filter fun Z => holes A Z = ∅

def repairs (A : Finset α → Finset α) (T : Finset α) : Finset α :=
  univ.filter fun k => k ∉ T ∧ holes A T ⊆ {k}

theorem mem_models (A : Finset α → Finset α) (Z : Finset α) :
    Z ∈ models A ↔ A Z ⊆ Z := by
  simp [models, holes, sdiff_eq_empty_iff_subset]

theorem mem_repairs (A : Finset α → Finset α) (T : Finset α) (k : α) :
    k ∈ repairs A T ↔ k ∉ T ∧ A T ⊆ insert k T := by
  rw [repairs, mem_filter, and_iff_right (mem_univ _), holes]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h j hj
    by_cases hjT : j ∈ T
    · exact mem_insert_of_mem hjT
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (h (mem_sdiff.mpr ⟨hj, hjT⟩))))
  · intro h j hj
    obtain ⟨hA, hn⟩ := mem_sdiff.mp hj
    exact mem_singleton.mpr ((mem_insert.mp (h hA)).resolve_right hn)

/-- For a fixed coordinate the two counts correspond by erasure and insertion. -/
theorem safe_repair_coord (A : Finset α → Finset α) (k : α) :
    (univ.filter fun Z => k ∈ safe A Z).card = (univ.filter fun T => k ∈ repairs A T).card := by
  refine card_bij' (fun Z _ => Z.erase k) (fun T _ => insert k T) ?_ ?_ ?_ ?_
  · intro Z h
    obtain ⟨hk, hsub⟩ := mem_filter.mp (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_repairs _ _ _).mpr
      ⟨notMem_erase _ _, by rwa [insert_erase hk]⟩⟩
  · intro T h
    obtain ⟨hk, hsub⟩ := (mem_repairs _ _ _).mp (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_insert_self _ _, by rwa [erase_insert hk]⟩⟩
  · exact fun _ h => insert_erase (mem_filter.mp (mem_filter.mp h).2).1
  · exact fun _ h => erase_insert ((mem_repairs _ _ _).mp (mem_filter.mp h).2).1

theorem horn_count (f : Finset α → Finset α) :
    ∑ Z, (f Z).card = ∑ k, (univ.filter fun Z => k ∈ f Z).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro Z _
  rw [← card_filter]
  simp

theorem safe_repair_total (A : Finset α → Finset α) :
    ∑ Z, (safe A Z).card = ∑ T, (repairs A T).card := by
  rw [horn_count (safe A), horn_count (repairs A)]
  exact sum_congr rfl fun k _ => safe_repair_coord A k

/-- Models admit every outside coordinate as a repair. A single hole
allows just that coordinate. Two or more holes allow none. -/
theorem repairs_card (A : Finset α → Finset α) (T : Finset α) :
    (repairs A T).card + (if holes A T = ∅ then T.card else 0) =
      (if holes A T = ∅ then Fintype.card α else 0) +
      (if (holes A T).card = 1 then 1 else 0) := by
  by_cases hz : holes A T = ∅
  · have h : repairs A T = univ \ T := by
      ext k
      simp [repairs, hz]
    have hle := card_le_univ T
    rw [h, card_sdiff_of_subset (subset_univ _), card_univ]
    simp [hz, Nat.sub_add_cancel hle]
  by_cases ho : (holes A T).card = 1
  · obtain ⟨k, hk⟩ := card_eq_one.mp ho
    have hn : k ∉ T := (mem_sdiff.mp (show k ∈ holes A T from hk.symm ▸ mem_singleton_self k)).2
    have h : repairs A T = {k} := by
      ext j
      simp [repairs, hk]
      grind
    simp [h, hz, ho]
  · have h : repairs A T = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro k hk
      have hsub : holes A T ⊆ {k} := (mem_filter.mp hk).2.2
      exact ho (card_eq_one.mpr ⟨k, (subset_singleton_iff.mp hsub).resolve_left hz⟩)
    simp [h, hz, ho]

theorem repairs_total (A : Finset α → Finset α) :
    (∑ T, (repairs A T).card) + (∑ T ∈ models A, T.card) =
      Fintype.card α * (models A).card +
      (univ.filter fun T => (holes A T).card = 1).card := by
  have h := sum_congr (rfl : (univ : Finset (Finset α)) = univ)
    (fun T _ => repairs_card A T)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← card_filter] at h
  simpa only [models, sum_const, smul_eq_mul, Nat.mul_comm (Fintype.card α)] using h

theorem safe_on_model {A : Finset α → Finset α} (h : Monotone A)
    {Z : Finset α} (hz : Z ∈ models A) : safe A Z = Z := by
  refine filter_true_of_mem ?_
  intro k _
  exact (h (erase_subset k Z)).trans ((mem_models _ _).mp hz)

/-- Count all incidences of a point and a safe deletion. The equality uses
addition only, so it also applies when the model average exceeds half. -/
theorem horn_identity {A : Finset α → Finset α} (h : Monotone A) :
    Fintype.card α * (models A).card +
      (univ.filter fun Z => (holes A Z).card = 1).card =
    2 * (∑ X ∈ models A, X.card) +
      ∑ Z with Z ∉ models A, (safe A Z).card := by
  have hm : (univ.filter fun Z => Z ∈ models A) = models A := by ext; simp
  have hp := sum_filter_add_sum_filter_not univ (fun Z => Z ∈ models A)
    (fun Z => (safe A Z).card)
  rw [hm] at hp
  have hs : (∑ Z ∈ models A, (safe A Z).card) = ∑ X ∈ models A, X.card := by
    exact sum_congr rfl fun _ hz => congrArg card (safe_on_model h hz)
  rw [hs] at hp
  rw [← repairs_total, ← safe_repair_total, ← hp]
  omega

/-- Each set with a single missing consequence pays one unit in the
nonmodel sum if it permits at least one safe deletion. -/
theorem horn_average {A : Finset α → Finset α} (h : Monotone A)
    (hs : ∀ Z, (holes A Z).card = 1 → (safe A Z).Nonempty) :
    2 * (∑ X ∈ models A, X.card) ≤ Fintype.card α * (models A).card := by
  have he : (univ.filter fun Z => (holes A Z).card = 1).card ≤
      ∑ Z with Z ∉ models A, (safe A Z).card := by
    rw [card_filter, sum_filter]
    refine sum_le_sum fun Z _ => ?_
    by_cases ho : (holes A Z).card = 1
    · have hz : Z ∉ models A := by
        intro hm
        have hem : holes A Z = ∅ := (mem_filter.mp hm).2
        simp [hem] at ho
      rw [ite_eq_left ho, ite_eq_left hz]
      exact card_pos.mpr (hs Z ho)
    · rw [ite_eq_right ho]
      exact Nat.zero_le _
  have hi := horn_identity h
  omega

/-- If all violations of a rule contain a common witness, deleting that
witness prevents the only missing consequence from being triggered. -/
theorem horn_common {A : Finset α → Finset α} (h : Monotone A)
    (hc : ∀ j, ∃ b, ∀ Z, j ∈ holes A Z → b ∈ Z) :
    2 * (∑ X ∈ models A, X.card) ≤ Fintype.card α * (models A).card := by
  apply horn_average h
  intro Z hz
  obtain ⟨j, hj⟩ := card_eq_one.mp hz
  obtain ⟨b, hb⟩ := hc j
  have hmem : j ∈ holes A Z := by rw [hj]; exact mem_singleton_self _
  refine ⟨b, mem_filter.mpr ⟨hb Z hmem, ?_⟩⟩
  intro k hk
  by_contra hn
  have hkZ : k ∈ holes A Z := mem_sdiff.mpr ⟨h (erase_subset b Z) hk, hn⟩
  rw [hj, mem_singleton] at hkZ
  subst k
  exact notMem_erase b Z (hb (Z.erase b)
    (mem_sdiff.mpr ⟨hk, fun h' => hn (erase_subset _ _ h')⟩))

end Trigger
