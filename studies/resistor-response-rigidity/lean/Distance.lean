import Twins

/-!
Exact distance of the calibration code. All pairs being compared have
identical baseline and sparse binary measurements.
-/

namespace Shunt
open Finset
open scoped Classical
noncomputable section

variable {V R : Type} [Fintype R] [Fintype V] [DecidableEq V]

def forcedRows (S : R → Finset V) (x y : V → ℝ) :=
  univ.filter fun j => Forced x y (S j)

def mismatches (a b : R → ℝ) := univ.filter fun j => a j ≠ b j

def word (A : Net V) (G : R → V → ℝ) (j : R) := response A (G j)

def Meets (S : R → Finset V) (z G : R → V → ℝ) :=
  ∀ j, Patch (S j) (z j) (G j)

/-- Quantify over all nonzero signings, encoded by the signs of x − y. -/
def Coverage (S : R → Finset V) (d : ℕ) :=
  ∀ x y : V → ℝ, x ≠ y → d ≤ (forcedRows S x y).card

def Separated (G : R → V → ℝ) (d : ℕ) :=
  ∀ A B : Net V, SparseMatch A B → A ≠ B → d ≤ (mismatches (word A G) (word B G)).card

variable {S : R → Finset V} {z G : R → V → ℝ} {A B : Net V} {d : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem forced_mem (S : R → Finset V) (x y : V → ℝ) (j : R) :
    j ∈ forcedRows S x y ↔ Forced x y (S j) := by simp [forcedRows]

omit [Fintype V] [DecidableEq V] in
theorem mismatch_mem (x y : R → ℝ) (j : R) : j ∈ mismatches x y ↔ x j ≠ y j := by
  simp [mismatches]

theorem forced_subset (h : Match A B) (hz : ∀ j, Binary (z j)) (hg : Meets S z G) :
    forcedRows S (base A) (base B) ⊆ mismatches (word A G) (word B G) := by
  intro j hj
  exact (mismatch_mem ..).mpr (forced_ne h (hz j) (hg j) ((forced_mem ..).mp hj))

/-- Exact attainment row by row for any fixed pair. -/
theorem attain_distance (h : Match A B) (hz : ∀ j, Binary (z j)) (S : R → Finset V) :
    ∃ G, Meets S z G ∧ mismatches (word A G) (word B G) = forcedRows S (base A) (base B) := by
  choose G hg he using fun j => attain_mask h (hz j) (S j)
  refine ⟨G,hg,?_⟩
  ext j
  rw [mismatch_mem, forced_mem]
  exact he j

theorem separated_of_coverage (hz : ∀ j, Binary (z j)) (hg : Meets S z G)
    (hc : Coverage S d) : Separated G d := by
  intro A B hab hne
  have h := match_of_sparse A B hab
  exact (hc _ _ (mt (recover A B h) hne)).trans (card_le_card (forced_subset h hz hg))

theorem universal_distance (S : R → Finset V) (hz : ∀ j, Binary (z j)) (d : ℕ) :
    (∀ G, Meets S z G → Separated G d) ↔ Coverage S d := by
  refine ⟨?_, fun h G hg => separated_of_coverage hz hg h⟩
  intro hu x y hne
  have h := star_match (plus x y) (plus y x)
  obtain ⟨G,hg,he⟩ := attain_distance h hz S
  have hn := hu G hg _ _ ((match_iff _ _).mp h) (star_distinct hne)
  have hh : forcedRows S (base (star (plus x y))) (base (star (plus y x))) =
      forcedRows S x y := by
    ext j
    rw [forced_mem,forced_mem,star_forced]
  rwa [he,hh] at hn

/-- No adversarial tuning is necessary for masks of size one and two.
The common intermediate setting may be chosen separately for each row. -/
theorem pair_distance (a b : R → V) {p : R → ℝ} (hp : ∀ j, 0 < p j ∧ p j < 1)
    (hz : ∀ j, Binary (z j)) (d : ℕ) :
    Separated (fun j => duo (a j) (b j) (p j) (z j)) d ↔
      Coverage (fun j => {a j,b j}) d := by
  refine ⟨?_, separated_of_coverage hz (fun j => duo_patch _ _ (hp j) (z j))⟩
  intro hu x y hne
  have he := hu _ _ ((match_iff _ _).mp (star_match (plus x y) (plus y x))) (star_distinct hne)
  apply le_trans he
  apply card_le_card
  intro j hj
  rw [forced_mem]
  rw [mismatch_mem] at hj
  exact (duo_exact x y _ _ (hp j) (hz j)).mp hj

end
end Shunt
