import Inverse
import Mathlib.Data.ZMod.Basic

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

def Circuit (c : E → Spin G) (S : Finset E) :=
  2 ≤ S.card ∧ Represents c unitSpin S ∧
    ∀ B ⊆ S, Represents c unitSpin B → B = ∅ ∨ B = S

theorem circuit_visible (h : Circuit c S) : Visible c S := by
  intro i hi
  by_contra hn
  push Not at hn
  have hf : Represents c unitSpin {i} := by
    intro x
    simp [bundle, unitSpin, hn]
  rcases h.2.2 _ (singleton_subset_iff.mpr hi) hf with he|he
  · exact (singleton_nonempty _).ne_empty he
  · have hp := h.1
    rw [← he, card_singleton] at hp
    omega

theorem circuit_reps (h : Circuit c S) {i : E} (hi : i ∈ S) :
    reps c (c i) S = {{i}, S.erase i} := by
  ext D
  rw [mem_insert, mem_singleton, mem_reps]
  constructor
  · rintro ⟨hD, hd⟩
    by_cases hh : i ∈ D
    · left
      have hr := neutral_diff (singleton_subset_iff.mpr hh) hd
        (by intro x; simp [bundle] : Represents c (c i) {i})
      rcases h.2.2 _ (sdiff_subset.trans hD) hr with he|he
      · exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) (singleton_subset_iff.mpr hh)
      · have : i ∈ D \ {i} := he.symm ▸ hi
        simp at this
    · right
      have hm : Represents c unitSpin (insert i D) := by
        intro x
        change (∏ j ∈ insert i D, c j x) = 1
        rw [prod_insert hh, show (∏ j ∈ D, c j x) = c i x from hd x, (c i).self]
      rcases h.2.2 _ (insert_subset hi hD) hm with he|he
      · exact ((insert_nonempty _ _).ne_empty he).elim
      · rw [← he, erase_insert hh]
  · rintro (rfl|rfl)
    · exact ⟨singleton_subset_iff.mpr hi, by intro x; simp [bundle]⟩
    · exact ⟨erase_subset _ _, erase_rep hi h.2.1⟩

theorem circuit_formula [Fintype G] (h : Circuit c S) {i : E} (hi : i ∈ S)
    (t : E → ℝ) :
    corr c (c i) t S = (t i + ∏ j ∈ S.erase i, t j) / (1 + ∏ j ∈ S, t j) := by
  have h0 : reps c unitSpin S = {∅, S} := by
    ext B
    rw [mem_insert, mem_singleton]
    constructor
    · intro hb
      exact h.2.2 _ (mem_reps.mp hb).1 (mem_reps.mp hb).2
    · rintro (rfl|rfl)
      · exact trivial_rep c S
      · exact mem_reps.mpr ⟨Subset.rfl, h.2.1⟩
  have hn : ({i} : Finset E) ≠ S.erase i := by
    intro he
    have : i ∈ S.erase i := he ▸ mem_singleton_self i
    exact notMem_erase _ _ this
  have he : (∅ : Finset E) ≠ S := by
    intro he
    rw [← he] at hi
    exact notMem_empty _ hi
  rw [corr, high_temp, part_series, circuit_reps h hi, h0, sum_pair hn, sum_pair he,
    prod_empty, prod_singleton]

def coord (i : E) : Spin (E → ZMod 2) where
  val x := if x i = 0 then 1 else -1
  add x y := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hh : (1 : ZMod 2) + 1 = 0 := by decide
    rw [Pi.add_apply]
    rcases h (x i) with h1|h1 <;> rcases h (y i) with h2|h2 <;> simp [h1, h2, hh]
  self x := by split <;> norm_num

def star (S : Finset E) (p : E) (i : E) : Spin (E → ZMod 2) :=
  if i = p then bundle coord (S.erase p) else coord i

theorem coords_independent {D : Finset E} (h : Represents coord unitSpin D) : D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  let x := fun j => if j = i then (1 : ZMod 2) else 0
  have hp : (∏ j ∈ D, coord j x) = 1 := h x
  rw [prod_eq_single_of_mem i hi (fun j _ hj => by simp [coord, x, hj])] at hp
  norm_num [coord, x] at hp

theorem star_full {p : E} (hp : p ∈ S) : Represents (star S p) unitSpin S := by
  intro x
  change (∏ j ∈ S, star S p j x) = 1
  rw [← prod_erase_mul _ _ hp]
  have he : (∏ j ∈ S.erase p, star S p j x) = bundle coord (S.erase p) x :=
    prod_congr rfl (fun _ hj => by rw [star, ite_eq_right (mem_erase.mp hj).1])
  rw [he, star, ite_eq_left rfl, Spin.self]

theorem star_circuit {p : E} (hp : p ∈ S) (hn : 2 ≤ S.card) : Circuit (star S p) S := by
  have aux (B : Finset E) (h : Represents (star S p) unitSpin B) (hnp : p ∉ B) :
      B = ∅ := by
    apply coords_independent
    intro x
    rw [← h x]
    exact prod_congr rfl fun j hj => by rw [star, ite_eq_right (show j ≠ p by
      intro he; exact hnp (he ▸ hj))]
  refine ⟨hn, star_full hp, fun B hB h => ?_⟩
  by_cases hb : p ∈ B
  · right
    have hz := aux _ (neutral_diff hB (star_full hp) h) (by simp [hb])
    exact Subset.antisymm hB (sdiff_eq_empty_iff_subset.mp hz)
  · exact Or.inl (aux B h hb)

end Frustration
