import TenthDefs

/-! # Cost of the different shapes of generator fibres

We count each fibre with its full cardinality. A four-member downset is
either a square or has no member of size two. In the latter case only
three members can contribute an internal edge.
-/

namespace Trigger
open Finset
noncomputable section

variable {α : Type} [LinearOrder α] {V : Finset α} {B D : Finset (Finset α)}

def extra (D : Finset (Finset α)) : ℝ :=
  2 * (∑ z ∈ D, (z.card : ℝ)) / (D.card : ℝ)

theorem shape_four (hd : D ⊆ V.powerset)
    (hh : ∀ z ∈ D, ∀ t : Finset α, t ⊆ z → t ∈ D) (hm : D.card = 4)
    (hs : ¬ ∃ A ∈ V.powerset, A.card = 2 ∧ D = A.powerset) :
    (∑ z ∈ D, z.card) ≤ 3 := by
  have hl (z : Finset α) (hz : z ∈ D) : z.card ≤ 1 := by
    by_contra h
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show 2 ≤ z.card by omega)
    have hsub : t.powerset ⊆ D := fun s h => hh z hz s ((mem_powerset.mp h).trans ht)
    have he : t.powerset = D := eq_of_subset_of_card_le hsub (by
      norm_num [card_powerset, hc, hm])
    exact hs ⟨t, mem_powerset.mpr (ht.trans (mem_powerset.mp (hd hz))), hc, he.symm⟩
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < D.card by omega)
  have h₀ : ∅ ∈ D := hh z hz _ (empty_subset _)
  rw [← add_sum_erase D _ h₀, card_empty, Nat.zero_add]
  calc
    _ ≤ ∑ _z ∈ D.erase ∅, 1 :=
      sum_le_sum fun z hz => hl z (mem_erase.mp hz).2
    _ = 3 := by simp [card_erase_of_mem h₀, hm]

theorem shape_large (hd : D ⊆ V.powerset)
    (hh : ∀ z ∈ D, ∀ t : Finset α, t ⊆ z → t ∈ D) (hm : 4 ≤ D.card)
    (hs : ¬ ∃ A ∈ V.powerset, A.card = 2 ∧ D = A.powerset) :
    5 * (∑ z ∈ D, z.card) ≤ D.card * D.card := by
  have he : 8 * (∑ z ∈ D, z.card) ≤ 4 * D.card + D.card * D.card := by
    exact_mod_cast (down_edges V D hd hh).2.2
  rcases lt_or_ge D.card 7 with h | h
  · have hx : D.card = 4 ∨ D.card = 5 ∨ D.card = 6 := by omega
    rcases hx with hx | hx | hx
    · have h₄ := shape_four hd hh hx hs
      rw [hx]
      omega
    · rw [hx] at he ⊢
      omega
    · rw [hx] at he ⊢
      omega
  · have hl := Nat.mul_le_mul_right D.card h
    omega

/-- Both bounds for one fibre, with each level counted by its size. -/
theorem shape_one (hn : D.Nonempty) (hd : D ⊆ V.powerset)
    (hh : ∀ z ∈ D, ∀ t : Finset α, t ⊆ z → t ∈ D) :
    let m := (D.card : ℝ)
    let p := if D.card ≤ 2 then m else 0
    let q := if D.card ≤ 3 then m else 0
    let s := if ∃ A ∈ V.powerset, A.card = 2 ∧ D = A.powerset then m else 0
    (q - p) / 18 + (m - q - s) / 10 ≤ m / 2 - extra D ∧
      (q - p) / 18 + m / 4 + p / 4 + (q - p) / 12 - 1 ≤ m / 2 - extra D := by
  have pos : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hn
  obtain ⟨_, he, he'⟩ := down_edges V D hd hh
  have hnneg : 0 ≤ (D.card : ℝ) / 2 - extra D := by
    rw [sub_nonneg, extra, div_le_iff₀ pos]
    linarith only [he]
  dsimp only
  have hs : (0 : ℝ) ≤
      if ∃ A ∈ V.powerset, A.card = 2 ∧ D = A.powerset then (D.card : ℝ) else 0 := by
    split
    · exact pos.le
    · exact le_rfl
  by_cases h₂ : D.card ≤ 2
  · rw [ite_eq_left h₂, ite_eq_left (show D.card ≤ 3 by omega)]
    have hle : (D.card : ℝ) ≤ 2 := by exact_mod_cast h₂
    constructor <;> linarith only [hnneg, hle, hs]
  rw [ite_eq_right h₂]
  by_cases h₃ : D.card ≤ 3
  · have hm : D.card = 3 := by omega
    have hm' : (D.card : ℝ) = 3 := by exact_mod_cast hm
    have hl : 4 * (∑ z ∈ D, z.card) ≤ D.card * D.card := by exact_mod_cast he
    rw [hm] at hl
    have hb : (∑ z ∈ D, (z.card : ℝ)) ≤ 2 := by
      exact_mod_cast show (∑ z ∈ D, z.card) ≤ 2 by omega
    have hc : extra D ≤ 4 / 3 := by
      rw [extra, hm']
      linarith only [hb]
    rw [ite_eq_left h₃]
    constructor <;> linarith only [hs, hm', hc]
  rw [ite_eq_right h₃]
  constructor
  · split
    · linarith only [hnneg]
    · rename_i hns
      have hl : 5 * (∑ z ∈ D, (z.card : ℝ)) ≤ (D.card : ℝ) * (D.card : ℝ) := by
        exact_mod_cast shape_large hd hh (by omega) hns
      rw [le_sub_comm, extra, div_le_iff₀ pos]
      linarith only [hl]
  · rw [le_sub_comm, extra, div_le_iff₀ pos]
    linarith only [he']

theorem shape_tally (hb : B ⊆ V.powerset) (hu : UC B)
    (P : Finset (Finset α) → Prop) [DecidablePred P] :
    (((Up V B).filter (fun y => P (basin V B (coreRow B y)))).card : ℝ) =
      ∑ x ∈ B, if P (basin V B x) then ((basin V B x).card : ℝ) else 0 := by
  calc
    _ = ∑ y ∈ Up V B, (if P (basin V B (coreRow B y)) then (1 : ℝ) else 0) := by
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [basin_split hb hu]
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ _z ∈ basin V B x, (if P (basin V B x) then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun z hz => ?_
          rw [(basin_eq hz).1]
        _ = _ := by simp

theorem shape_cost {V : Finset α} {B : Finset (Finset α)}
    (hb : B ⊆ V.powerset) (hu : UC B) :
    let u := ((Up V B).card : ℝ)
    let p := ((lowSet V B 2).card : ℝ)
    let q := ((lowSet V B 3).card : ℝ)
    let s := ((squareSet V B).card : ℝ)
    let c := u / 2 - ∑ x ∈ B, extra (basin V B x)
    (q - p) / 18 + (u - q - s) / 10 ≤ c ∧
      (q - p) / 18 + u / 4 + p / 4 + (q - p) / 12 - (B.card : ℝ) ≤ c := by
  have hc (x : Finset α) (hx : x ∈ B) :=
    shape_one (basin_data hb hx).1 (basin_data hb hx).2.1 (basin_data hb hx).2.2
  have h₁ := sum_le_sum (s := B) fun x hx => (hc x hx).1
  have h₂ := sum_le_sum (s := B) fun x hx => (hc x hx).2
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
    at h₁ h₂
  dsimp only
  rw [basin_card hb hu, lowSet, lowSet, squareSet,
    shape_tally hb hu (fun D => D.card ≤ 2),
    shape_tally hb hu (fun D => D.card ≤ 3),
    shape_tally hb hu (fun D => ∃ A ∈ V.powerset, A.card = 2 ∧ D = A.powerset)]
  exact ⟨h₁, h₂⟩

end
end Trigger
