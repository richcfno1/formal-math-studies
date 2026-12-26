import Firing

/-!
The free test is necessary on every base graph and sufficient on a tree.
This module eliminates the universal quantifier over all effective attacks.
-/
open Finset
namespace Bundle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D E b : V → ℤ} {m r : ℤ}

def shortfall (c : V → ℤ) (t : ℤ) : ℤ := ∑ i, max 0 (t - c i)

def Score (m : ℤ) (D : V → ℤ) (t : ℤ) : ℤ :=
  quota m D * t - shortfall (price m D) t

theorem demand_bill (hm : 1 ≤ m) (D : V → ℤ) (he : Effective E) :
    bill m (price m D) (demand m D E) ≤ degree E :=
  sum_le_sum fun i _ => (fee_le_iff hm D he i _).mpr le_rfl

theorem buy (hm : 1 ≤ m) (D b : V → ℤ) :
    ∃ E, Effective E ∧ degree E = bill m (price m D) b ∧ ∀ i, b i ≤ demand m D E i := by
  let E := fun i => fee m (price m D i) (b i)
  have he : Effective E := fun _ => le_max_left ..
  exact ⟨E, he, rfl, fun i => (fee_le_iff hm D he i _).mp le_rfl⟩

/-- Only a budget and coordinate costs remain. The base graph still appears in the
requirement that the chosen packet vector be covered by the quotient divisor. -/
theorem packet_rank (hm : 1 ≤ m) :
    RankGE G m D r ↔ ∀ b, Effective b → bill m (price m D) b ≤ r →
      ∃ f, ∀ i, b i ≤ quot m D i + lap G f i := by
  constructor
  · intro h b _ hb
    obtain ⟨E, he, hd, hle⟩ := buy hm D b
    obtain ⟨f,hf⟩ := (covers_iff hm).mp (h E he (hd.trans_le hb))
    exact ⟨f, fun i => (hle i).trans (hf i)⟩
  · intro h E he hd
    exact (covers_iff hm).mpr
      (h _ (demand_nonneg hm D he) ((demand_bill hm D he).trans hd))

theorem free_packets (hm : 1 ≤ m) :
    FreeRank m D r ↔ ∀ b, Effective b → bill m (price m D) b ≤ r → degree b < quota m D := by
  constructor
  · intro h b _ hb
    obtain ⟨E, he, hd, hle⟩ := buy hm D b
    exact lt_of_le_of_lt (sum_le_sum fun i _ => hle i) (h E he (hd.trans_le hb))
  · intro h E he hd
    exact h _ (demand_nonneg hm D he) ((demand_bill hm D he).trans hd)

theorem quota_pos (hm : 1 ≤ m) (hr : 0 ≤ r) (h : FreeRank m D r) : 1 ≤ quota m D := by
  have h0 : bill m (price m D) 0 = 0 := by
    apply sum_eq_zero
    intro i _
    have := (price_range hm D i).2
    simp [fee]
    omega
  have h' := (free_packets hm).mp h 0 (fun _ => le_rfl) (h0.trans_le hr)
  simpa [degree] using (show degree (0 : V → ℤ) + 1 ≤ quota m D from h')

theorem fee_bound {b c t m : ℤ} (hb : 0 ≤ b) (ht : t ≤ m) :
    b * t - max 0 (t - c) ≤ fee m c b := by
  unfold fee
  by_cases h : b = 0
  · simp [h]
  · have := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ b - 1 by omega)
    nlinarith [le_max_right 0 (t - c), le_max_right 0 (m * (b - 1) + c)]

theorem weak_duality {c : V → ℤ} {t : ℤ} (hb : Effective b) (ht : t ≤ m) :
    degree b * t - shortfall c t ≤ bill m c b := by
  unfold degree shortfall bill
  rw [sum_mul, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => fee_bound (hb i) ht

theorem free_of_score (hm : 1 ≤ m) {t : ℤ} (ht : 1 ≤ t) (htm : t ≤ m)
    (hs : r + 1 ≤ Score m D t) : FreeRank m D r := by
  apply (free_packets hm).mpr
  intro b hb hd
  by_contra! h
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ t by omega)
  unfold Score at hs
  linarith [weak_duality (c := price m D) hb htm]

variable [DecidableEq V] [Nonempty V]

theorem threshold (hm : 1 ≤ m) (hr : 0 ≤ r) :
    FreeRank m D r ↔ ∃ t, 1 ≤ t ∧ t ≤ m ∧ r + 1 ≤ Score m D t := by
  refine ⟨fun h => ?_, fun ⟨_,ht,htm,hs⟩ => free_of_score hm ht htm hs⟩
  obtain ⟨b,t,hb,hp,ht,htm,he⟩ :=
    packet_duality hm (quota_pos hm hr h) (price_range hm D)
  refine ⟨t,ht,htm,?_⟩
  by_contra! hs
  have hd : bill m (price m D) b ≤ r := by
    change bill m (price m D) b = Score m D t at he
    omega
  exact (show degree b = quota m D from hp).not_lt ((free_packets hm).mp h b hb hd)

theorem tree_rank (hm : 1 ≤ m) (hr : 0 ≤ r) (hG : G.IsTree) :
    RankGE G m D r ↔ ∃ t, 1 ≤ t ∧ t ≤ m ∧ r + 1 ≤ Score m D t :=
  Iff.trans ⟨free_of_rank hm, rank_of_free hm hG⟩ (threshold hm hr)

end Bundle
