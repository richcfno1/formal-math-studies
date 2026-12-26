import Extremal
import Classes

/-!
A single-chip removal from a degree minimizer must destroy the free test.
Each critical removal produces two exact packet allocations and forces a
principal unit transfer on the base graph.
-/

namespace Bundle
open Finset

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m r : ℤ} {D : V → ℤ}

/-- Tight degree leaves no slack in packet coverage. -/
theorem packet_exact (hm : 1 ≤ m) (h : RankGE G m D r) {a : V → ℤ}
    (ha : Effective a) (hc : bill m (price m D) a ≤ r)
    (hd : degree a = quota m D - 1) :
    ∃ f, ∀ i, a i = quot m D i + lap G f i := by
  obtain ⟨f,hf⟩ := (packet_rank hm).mp h a ha hc
  have he : ∑ i, a i = ∑ i, (quot m D i + lap G f i) := by
    rw [sum_add_distrib, lap_sum, add_zero]
    simpa [quota, degree] using hd
  exact ⟨f, fun i => (sum_eq_sum_iff_of_le (fun j _ => hf j)).mp he i (mem_univ i)⟩

theorem constant_rank (G : SimpleGraph V) (m r : ℤ) : RankGE G m (fun _ => r) r := by
  intro E he hd
  refine ⟨0, fun i => ?_⟩
  have hle : E i ≤ degree E := single_le_sum (f := E) (fun j _ => he j) (mem_univ i)
  simpa [lap] using hle.trans hd

theorem bill_zero (hm : 1 ≤ m) (D : V → ℤ) : bill m (price m D) 0 = 0 := by
  apply sum_eq_zero
  intro i _
  have := (price_range hm D i).2
  simp [fee]
  omega

variable [DecidableEq V]

/-- When the quotient divisor has degree zero, each residue pays for
an entire rank-r attack on that vertex. -/
theorem price_of_quota_one (hm : 1 ≤ m) (h : FreeRank m D r)
    (hq : quota m D = 1) (i : V) : r + 1 ≤ price m D i := by
  by_contra! hlt
  have he : bill m (price m D) (unitAt i) = price m D i := by
    simpa [bill_zero hm] using bill_insert_empty (b := 0) (i := i) (price_range hm D) rfl
  have hbad := (free_packets hm).mp h (unitAt i) (unit_eff i) (he.trans_le (by omega))
  rw [degree_unit, hq] at hbad
  omega

theorem degree_of_quota_one (hm : 1 ≤ m) (h : FreeRank m D r)
    (hq : quota m D = 1) : (Fintype.card V : ℤ) * r ≤ degree D := by
  have hl : (∑ _ : V, (r + 1)) ≤ degree (price m D) :=
    sum_le_sum fun i _ => price_of_quota_one hm h hq i
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_add, mul_one] at hl
  rw [degree_eq m D, hq, sub_self, mul_zero]
  omega

/-- Moving a unit from the divisor to the attack leaves residual quotients
unchanged. The quota shifts by the same amount as the total demand. -/
theorem demand_shift (m : ℤ) (D E : V → ℤ) (i : V) :
    degree (demand m (D - unitAt i) E) - quota m (D - unitAt i) =
      degree (demand m D (E + unitAt i)) - quota m D := by
  have h : demand m (D - unitAt i) E - quot m (D - unitAt i) =
      demand m D (E + unitAt i) - quot m D := by
    funext j
    simp only [Pi.sub_apply, demand, Pi.add_apply]
    rw [show D j - unitAt i j - E j = D j - (E j + unitAt i j) by omega]
    omega
  have hh := congrArg degree h
  rw [degree_sub, degree_sub] at hh
  unfold quota
  omega

/-- A critical vertex is used by a quota-sized allocation costing at most r+1.
This argument does not require a choice among optimal thresholds. -/
theorem critical_packet (hm : 1 ≤ m) (h : FreeRank m D r) (i : V)
    (hfail : ¬ FreeRank m (D - unitAt i) r) :
    ∃ b, Effective b ∧ degree b = quota m D ∧
      bill m (price m D) b ≤ r + 1 ∧ 1 ≤ b i := by
  unfold FreeRank at hfail
  push Not at hfail
  obtain ⟨E,he,hd,hbad⟩ := hfail
  let b := demand m D (E + unitAt i)
  let a := demand m D E
  have hbe : Effective (E + unitAt i) := fun j => add_nonneg (he j) (unit_eff i j)
  have hlo : quota m D ≤ degree b := by
    have := demand_shift m D E i
    unfold b
    omega
  have ha : degree a < quota m D := h E he hd
  have hdiff : degree b - degree a = b i - a i := by
    rw [← degree_sub]
    unfold degree
    apply sum_eq_single_of_mem i (mem_univ i)
    intro j _ hj
    simp [b, a, demand, unitAt, hj]
  have hstep : b i ≤ a i + 1 := by
    have hi := (demand_le hm D E i (a i)).mp le_rfl
    apply (demand_le hm D (E + unitAt i) i _).mpr
    rw [Pi.add_apply, mul_add, mul_one]
    have hu : unitAt i i = 1 := by simp [unitAt]
    omega
  have hnn : 0 ≤ a i := demand_nonneg hm D he i
  refine ⟨b, demand_nonneg hm D hbe, by omega, (demand_bill hm D hbe).trans ?_, by omega⟩
  rw [degree_add, degree_unit]
  omega

variable [Nonempty V]

/-- Having a second packet available at a free minimum forces every
degree-zero transfer to be principal on the base graph. -/
theorem tree_of_quota (hm : 1 ≤ m) (hg : G.Connected)
    (h : RankGE G m D r)
    (hmin : ∀ D' : V → ℤ, FreeRank m D' r → degree D ≤ degree D')
    (hq : 2 ≤ quota m D) : G.IsTree := by
  have hf := free_of_rank hm h
  obtain ⟨w,_,hw⟩ := exists_min_image univ (price m D) univ_nonempty
  apply lap_tree hg
  apply lap_of_swaps G w
  intro i
  have hfail : ¬ FreeRank m (D - unitAt i) r := by
    intro h'
    have hle := hmin _ h'
    rw [degree_sub, degree_unit] at hle
    omega
  obtain ⟨b,hb,hbq,hcost,hi⟩ := critical_packet hm hf i hfail
  obtain ⟨a,ha,has,hca,hca',ha'⟩ :=
    pivot (price_range hm D) (fun j => hw j (mem_univ j)) hb hi (hq.trans hbq.ge)
  have hda : degree a = quota m D - 1 := by rw [← hbq]; exact has
  have hda' : degree (a + unitAt i - unitAt w) = quota m D - 1 := by
    rw [degree_sub, degree_add, degree_unit, degree_unit, hda]
    omega
  obtain ⟨f,hf'⟩ := packet_exact hm h ha (by omega) hda
  obtain ⟨g,hg'⟩ := packet_exact hm h ha' (by omega) hda'
  refine ⟨g - f, ?_⟩
  rw [lap_sub]
  funext j
  change lap G g j - lap G f j = unitAt i j - unitAt w j
  have hj := hg' j
  rw [Pi.sub_apply, Pi.add_apply, hf' j] at hj
  omega

/-- Below the constant-divisor bound, attaining the free minimum forces
the underlying graph to be a tree. -/
theorem rigid_minimum (hm : 1 ≤ m) (hr : 0 ≤ r) (hg : G.Connected)
    (h : RankGE G m D r)
    (hmin : ∀ D' : V → ℤ, FreeRank m D' r → degree D ≤ degree D')
    (hsmall : degree D < (Fintype.card V : ℤ) * r) : G.IsTree := by
  have hf := free_of_rank hm h
  have hq : 2 ≤ quota m D := by
    have := quota_pos hm hr hf
    have hne : quota m D ≠ 1 := fun h1 => hsmall.not_ge (degree_of_quota_one hm hf h1)
    omega
  exact tree_of_quota hm hg h hmin hq

/-- On a connected base with a cycle the only possible free minimum is
the class of the constant divisor. -/
theorem non_tree_minimum (hm : 1 ≤ m) (hr : 0 ≤ r) (hg : G.Connected)
    (hnt : ¬ G.IsTree) (h : RankGE G m D r)
    (hmin : ∀ D' : V → ℤ, FreeRank m D' r → degree D ≤ degree D') :
    Equivalent G m D (fun _ => r) := by
  have hf := free_of_rank hm h
  have hq : quota m D = 1 := by
    have hpos := quota_pos hm hr hf
    have hlt := mt (tree_of_quota hm hg h hmin) hnt
    omega
  have hd : degree D = Fintype.card V * r := by
    refine le_antisymm ?_ (degree_of_quota_one hm hf hq)
    simpa [degree] using hmin _ (free_of_rank hm (constant_rank G m r))
  have hp : ∀ i, r + 1 = price m D i := by
    have he : (∑ _ : V, (r + 1)) = degree (price m D) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_add, mul_one]
      rw [degree_eq m D, hq, sub_self, mul_zero] at hd
      omega
    exact fun i => (sum_eq_sum_iff_of_le (fun j _ => price_of_quota_one hm hf hq j)).mp
      he i (mem_univ i)
  obtain ⟨f,hf'⟩ := packet_exact hm h (a := 0) (fun _ => le_rfl)
    ((bill_zero hm D).trans_le hr) (by simp [degree, hq])
  refine ⟨f, fun i => ?_⟩
  have he : (0 : ℤ) = quot m D i + lap G f i := hf' i
  rw [decompose m D i, ← hp i]
  linarith [congrArg (m * ·) he]

/-- The rectangle minimum is exact on all trees. On any other connected
base, the parity-dependent transition is necessary and sufficient. -/
theorem equality_iff (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card V)
    (hg : G.Connected) :
    Gonality G m r (bound (Fintype.card V) m r) ↔
      G.IsTree ∨ transition (Fintype.card V) r ≤ m := by
  have hr0 : 0 ≤ r := by omega
  have ht := transition_iff (show (2 : ℤ) ≤ Fintype.card V by omega) hm hr
  constructor
  · rintro ⟨⟨D,h,hd⟩,_⟩
    by_cases hsmall : degree D < (Fintype.card V : ℤ) * r
    · left
      exact rigid_minimum hm hr0 hg h (fun _ h' => hd.trans_le (free_lower hm hr0 h')) hsmall
    · right
      have hu : bound (Fintype.card V) m r ≤ Fintype.card V * r := by
        simpa [degree] using universal_lower hm hr0 (constant_rank G m r)
      exact ht.mp (by omega)
  · rintro (h | h)
    · exact tree_gonality hm hr0 h
    · refine ⟨⟨_, constant_rank G m r, ?_⟩, fun _ h' => universal_lower hm hr0 h'⟩
      simp [degree, ht.mpr h]

/-- At and above the transition a connected non-tree has a unique minimum
class, represented by r chips at every vertex. -/
theorem constant_unique (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card V)
    (hg : G.Connected) (hnt : ¬ G.IsTree) (ht : transition (Fintype.card V) r ≤ m) :
    RankGE G m D r ∧ degree D = Fintype.card V * r ↔ Equivalent G m D (fun _ => r) := by
  have hr0 : 0 ≤ r := by omega
  constructor
  · rintro ⟨h,hd⟩
    have he := (transition_iff (show (2 : ℤ) ≤ Fintype.card V by omega) hm hr).mpr ht
    exact non_tree_minimum hm hr0 hg hnt h
      (fun _ h' => (hd.trans he.symm).trans_le (free_lower hm hr0 h'))
  · intro he
    refine ⟨(rank_equiv he).mpr (constant_rank G m r), ?_⟩
    obtain ⟨f,hf⟩ := he
    have hs := sum_congr (s₁ := univ) rfl (fun i _ => hf i)
    simp only [sum_add_distrib, ← mul_sum, lap_sum, mul_zero, add_zero,
      sum_const, card_univ, nsmul_eq_mul] at hs
    exact hs.symm

end Bundle
