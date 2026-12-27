import Defect

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

def Visible (c : E → Spin G) (S : Finset E) :=
  ∀ i ∈ S, ∃ x, c i x ≠ 1

def Width (c : E → Spin G) (S : Finset E) (r : ℕ) :=
  ∀ i ∈ S, ∀ D ∈ atoms c (c i) S, D.card ≤ r

def Consistent (c : E → Spin G) (S : Finset E) (s : E → ℝ) :=
  ∀ B ∈ reps c unitSpin S, (∏ i ∈ B, s i) = 1

theorem trivial_rep (c : E → Spin G) (S : Finset E) : ∅ ∈ reps c unitSpin S :=
  mem_reps.mpr ⟨empty_subset _, by intro x; simp [bundle, unitSpin]⟩

theorem own_atom (v : Visible c S) {i : E} (hi : i ∈ S) :
    {i} ∈ atoms c (c i) S := by
  refine mem_atoms.mpr ⟨singleton_subset_iff.mpr hi, ?_, ?_⟩
  · intro x
    simp [bundle]
  · intro D hd h
    by_cases hD : i ∈ D
    · exact Subset.antisymm hd (singleton_subset_iff.mpr hD)
    · have hz : D = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
        hD ((mem_singleton.mp (hd hj)) ▸ hj)
      obtain ⟨x, hx⟩ := v i hi
      exact (hx (by simpa [hz, bundle] using (h x).symm)).elim

theorem width_bound (c : E → Spin G) (S : Finset E) :
    Width c S (max 1 (S.card - 1)) := by
  intro i hi D hd
  obtain ⟨hD, hir⟩ := mem_atoms.mp hd
  by_cases h : i ∈ D
  · have he := hir.2 {i} (singleton_subset_iff.mpr h) (by intro x; simp [bundle])
    rw [← he, card_singleton]
    exact le_max_left _ _
  · have hsub : D ⊆ S.erase i := subset_erase.mpr ⟨hD, h⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hi] at hle
    exact hle.trans (le_max_right _ _)

theorem erase_rep {i : E} (hi : i ∈ B) (h : Represents c unitSpin B) :
    Represents c (c i) (B.erase i) := by
  intro x
  have hp : bundle c (B.erase i) x * c i x = bundle c B x := prod_erase_mul _ _ hi
  rw [h x] at hp
  change _ = (1 : ℝ) at hp
  calc
    _ = bundle c (B.erase i) x * c i x * c i x := by rw [mul_assoc, (c i).self, mul_one]
    _ = c i x := by rw [hp, one_mul]

theorem circuits_suffice {T : Finset E} {s : E → ℝ} (ts : T ⊆ S)
    (hs : ∀ i ∈ T, s i * s i = 1)
    (h : ∀ i ∈ T, ∀ D ∈ atoms c (c i) S, D ⊆ T → (∏ j ∈ D, s j) = s i) :
    Consistent c T s := by
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hb
    obtain ⟨hB, hr⟩ := mem_reps.mp hb
    rcases B.eq_empty_or_nonempty with he|⟨i, hi⟩
    · rw [he, prod_empty]
    have hE : B.erase i ∈ reps c (c i) S :=
      mem_reps.mpr ⟨(erase_subset i B).trans (hB.trans ts), erase_rep hi hr⟩
    obtain ⟨D, hd, hD⟩ := atom_below hE
    have hdB := hD.trans (erase_subset i B)
    have hc : Represents c unitSpin (B.erase i \ D) :=
      neutral_diff hD (erase_rep hi hr) (mem_atoms.mp hd).2.1
    have hk := ih (B.erase i \ D) (Finset.ssubset_of_subset_of_ssubset sdiff_subset
      (erase_ssubset hi)) (mem_reps.mpr ⟨sdiff_subset.trans
        ((erase_subset i B).trans hB), hc⟩)
    rw [← prod_erase_mul _ _ hi, ← prod_sdiff hD, hk, one_mul,
      h i (hB hi) D hd (hdB.trans hB), hs i (hB hi)]

variable [Fintype G]

theorem recover_signs {s : E → ℝ} (hs : ∀ i ∈ S, s i * s i = 1)
    (hc : Consistent c S s) : ∃ y, ∀ i ∈ S, c i y = s i := by
  have hp : 0 < part c s S := by
    rw [part_series]
    exact sum_pos (fun B hb => (hc B hb).symm ▸ zero_lt_one)
      ⟨∅, trivial_rep c S⟩
  by_contra hn
  have hz (x : G) : weight c s S x = 0 := by
    have hx : ¬ ∀ i ∈ S, c i x = s i := fun h => hn ⟨x, h⟩
    obtain ⟨i, h⟩ := not_forall.mp hx
    obtain ⟨hi, he⟩ := not_forall.mp h
    apply prod_eq_zero hi
    have hh : (c i x - s i) * (c i x + s i) = 0 := by
      nlinarith [(c i).self x, hs i hi]
    have hm := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr he)
    rw [show c i x = -s i by linarith, mul_neg, hs i hi]
    ring
  rw [part, show weight c s S = fun _ => 0 from funext hz, avg_const] at hp
  exact lt_irrefl _ hp

theorem signs_characterization {s : E → ℝ} (hs : ∀ i ∈ S, s i * s i = 1) :
    (∃ y, ∀ i ∈ S, c i y = s i) ↔ Consistent c S s := by
  refine ⟨?_, recover_signs hs⟩
  rintro ⟨y, hy⟩ B hb
  obtain ⟨hB, hr⟩ := mem_reps.mp hb
  exact (prod_congr rfl fun i hi => (hy i (hB hi)).symm).trans (hr y)

end Frustration
