import Binary
import Saddle
/-! Inverse design. Starting with deterministic screening, insert arbitrary
ties on inactive days without moving the optimal ratio or any dual price. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

theorem preserve (l : Law b L) (m : Law b M) (hb : 0 < b) (hc : Critical b L r)
    (hu : ∀ i ≤ b, 1 ≤ col b M r (price b L r) i)
    (he : ∀ i ≤ b, 0 < price b L r i → col b M r (price b L r) i = 1) :
    Critical b M r ∧ ∀ i ≤ b, price b L r i = price b M r i := by
  have eq : ∀ i ≤ b, price b L r i = price b M r i := fun _ h => fixed_unique
    (fun i hi => (fixed_character m hb hi).mpr
      ⟨(price_cover l hb r).pos i hi,hu i hi,he i hi⟩) h
  refine ⟨⟨hc.1,Eq.trans ?_ hc.2⟩,eq⟩
  unfold score cost
  refine sum_congr rfl fun i hi => ?_
  rw [eq i (mem_days.mp hi)]

def pivot (b : ℕ) (r : ℝ) (y : ℕ → ℝ) (i : ℕ) :=
  (1 - col b (dark b) r y i) / (col b bright r y i - col b (dark b) r y i)

theorem pivot_interval (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hi : i ≤ b) (hz : price b L r i = 0) :
    0 < pivot b r (price b L r) i ∧ pivot b r (price b L r) i < 1 := by
  have hi' := hi.lt_of_ne fun e => by subst i; exact (price_end_pos hb L r).ne' hz
  have hl := dark_slack l hb (zero_le_one.trans hc.1) hi hz
  have hu := bright_excess l hb (critical_gt hc) hi'
  have hp := sub_pos.mpr (hl.trans hu)
  exact ⟨div_pos (sub_pos.mpr hl) hp,(div_lt_one hp).mpr (sub_lt_sub_right hu _)⟩

/-- A and T prescribe mandatory and optional days. Their complement in
0..b is forbidden. The mandatory set must contain b. -/
theorem inverse_design (hb : 0 < b) (A T : ℕ → Prop) (ha : A b)
    (hd : ∀ i ≤ b, T i → ¬ A i) {r : ℝ} (hc : Critical b (loss (screen b A)) r) :
    ∃ q, ∃ hq : Prob q,
      let L := loss (lottery b q hq)
      Critical b L r ∧
      (∀ i ≤ b, price b L r i = price b (loss (screen b A)) r i) ∧
      (∀ i ≤ b, (0 < price b L r i ↔ A i) ∧ (Tie b L r i ↔ T i)) := by
  classical
  let L := loss (screen b A)
  let y := price b L r
  let q := fun i => if i ≤ b ∧ T i then pivot b r y i else selector A i
  have l : Law b L := channel_law (screen b A) b
  have hz (i : ℕ) (hi : i ≤ b) (ht : T i) : y i = 0 :=
    le_antisymm (le_of_not_gt (mt (screen_active ha hb hc hi).mp (hd i hi ht)))
      ((price_cover l hb r).pos i hi)
  have hq : Prob q := by
    intro i
    unfold q
    split
    · rename_i h
      have hp := pivot_interval l hb hc h.1 (hz i h.1 h.2)
      exact ⟨hp.1.le,hp.2.le⟩
    · exact selector_prob A i
  let M := loss (lottery b q hq)
  have m : Law b M := channel_law _ b
  have eq (i : ℕ) (hi : i ≤ b) (ht : T i) : col b M r y i = 1 := by
    have hlt := hi.lt_of_ne fun e => by subst i; exact hd _ le_rfl ht ha
    have hl := dark_slack l hb (zero_le_one.trans hc.1) hi (hz i hi ht)
    have hu := bright_excess l hb (critical_gt hc) hlt
    have hp := sub_pos.mpr (hl.trans hu)
    rw [show M = loss (lottery b q hq) from rfl,lottery_column,
      show q i = pivot b r y i from ite_eq_left ⟨hi,ht⟩,pivot,
      div_mul_cancel₀ _ hp.ne',add_sub_cancel]
  have same (i : ℕ) (ht : ¬T i) : col b M r y i = col b L r y i := by
    unfold M L screen
    rw [lottery_column,lottery_column,show q i = selector A i from
      ite_eq_right fun h => ht h.2]
  have hu (i : ℕ) (hi : i ≤ b) : 1 ≤ col b M r y i := by
    by_cases ht : T i
    · exact (eq i hi ht).ge
    · exact ((price_cover l hb r).covers i hi).trans_eq (same i ht).symm
  have htight (i : ℕ) (hi : i ≤ b) (hp : 0 < y i) : col b M r y i = 1 :=
    (same i (fun ht => hp.ne' (hz i hi ht))).trans (price_tight l hb hi hp)
  obtain ⟨hr,hy⟩ := preserve l m hb hc hu htight
  refine ⟨q,hq,hr,fun _ h => (hy _ h).symm,fun i hi => ?_⟩
  change (0 < price b M r i ↔ A i) ∧ (Tie b M r i ↔ T i)
  rw [Tie,← hy i hi,← column_congr b M r i hy]
  refine ⟨screen_active ha hb hc hi,?_,fun h => ⟨hz i hi h,eq i hi h⟩⟩
  rintro ⟨h₁,h₂⟩
  by_contra hn
  have hna := mt (screen_active ha hb hc hi).mpr (not_lt.mpr h₁.le)
  exact (screen_forbidden ha hb hc hi hna).ne (h₂.symm.trans (same i hn))

end Ski
