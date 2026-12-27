import Extremal

/-!
Reflection before optimization. The shifted price 0, which can occur on taking
a complement, contributes the same score as price m one quotient lower.
-/

open Finset
namespace Bundle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m r t : ℤ} {D : V → ℤ}

/-- Vertex degrees before replacing the edges by bundles. -/
noncomputable def valency (G : SimpleGraph V) (i : V) : ℤ := by
  classical
  exact (G.degree i : ℤ)

/-- The canonical divisor with each original edge taken m times. -/
noncomputable def canonical (G : SimpleGraph V) (m : ℤ) (i : V) : ℤ :=
  m * valency G i - 2

theorem degree_valency (G : SimpleGraph V) :
    degree (valency G) = 2 * Nat.card G.edgeSet := by
  classical
  unfold degree valency
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  simp [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

omit [Fintype V] in
theorem price_of_repr (hm : 1 ≤ m) (i : V) (q c : ℤ)
    (hd : D i = m * q + c - 1) (hc : 1 ≤ c ∧ c ≤ m) :
    price m D i = c ∧ quot m D i = q := by
  have hp : price m D i = c := by
    rw [price, hd, show m * q + c - 1 = c - 1 + m * q by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have h := decompose m D i
  rw [hp] at h
  exact ⟨hp, mul_left_cancel₀ (by omega : m ≠ 0) (by omega)⟩

/-- Allow a zero shifted price when evaluating the score. -/
theorem score_repr (hm : 1 ≤ m) (q c : V → ℤ)
    (hd : ∀ i, D i = m * q i + c i - 1) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ m)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m D t = (degree q + 1) * t - shortfall c t := by
  unfold Score quota degree shortfall
  rw [add_mul, add_mul, add_sub_right_comm, add_sub_right_comm _ (1 * t) (∑ i, max 0 (t - c i))]
  rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : c i = 0
  · have hi := hd i
    rw [h] at hi
    obtain ⟨hp,hq⟩ := price_of_repr (D := D) hm i (q i - 1) m (by linarith) ⟨hm,le_rfl⟩
    rw [hp, hq, h, sub_mul, one_mul]
    omega
  · obtain ⟨hp,hq⟩ := price_of_repr hm i _ _ (hd i) (by have := hc i; omega)
    rw [hp,hq]

/-- Before optimization the correction term records the cycle count of the base. -/
theorem score_reflection_general (G : SimpleGraph V) (hm : 1 ≤ m)
    (D : V → ℤ) (t : ℤ) (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m D t - Score m (canonical G m - D) (m - t) =
    degree D - (Fintype.card V - 1) * (m - 1) + 1 -
      2 * (Nat.card G.edgeSet + 1 - Fintype.card V : ℤ) * (m - t) := by
  let q := fun i => valency G i - quot m D i - 1
  let c := fun i => m - price m D i
  have hd : ∀ i, (canonical G m - D) i = m * q i + c i - 1 := by
    intro i
    simp only [Pi.sub_apply, canonical, q, c]
    linarith [decompose m D i]
  have hc : ∀ i, 0 ≤ c i ∧ c i ≤ m := by
    intro i
    have := price_range hm D i
    unfold c
    omega
  have hs : shortfall c (m - t) = surplus (price m D) t := by
    apply sum_congr rfl
    intro i _
    unfold c
    omega
  have hq : degree q + 1 = 2 * Nat.card G.edgeSet + 2 - Fintype.card V - quota m D := by
    have hv := degree_valency G
    unfold degree at hv
    simp only [degree, q, quota, sum_sub_distrib, hv, sum_const, card_univ]
    ring
  rw [score_repr hm q c hd hc (by omega) (by omega), hs, hq, degree_eq m D,
    split_price (price m D) t, Score]
  ring

theorem score_reflection (hG : G.IsTree) (hm : 1 ≤ m) (D : V → ℤ) (t : ℤ)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m D t - Score m (canonical G m - D) (m - t) =
    degree D - (Fintype.card V - 1) * (m - 1) + 1 := by
  have he := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  rw [Nat.card_eq_fintype_card (α := V)] at he
  have h0 : (Nat.card G.edgeSet + 1 - Fintype.card V : ℤ) = 0 := by omega
  rw [score_reflection_general G hm D t ht htm, h0, mul_zero, zero_mul, sub_zero]

/-- Away from the upper endpoint a single reflection test detects trees. -/
theorem reflection_iff_tree (hG : G.Connected) (hm : 1 ≤ m)
    (D : V → ℤ) (t : ℤ) (ht : 0 ≤ t) (htm : t < m) :
    Score m D t - Score m (canonical G m - D) (m - t) =
      degree D - (Fintype.card V - 1) * (m - 1) + 1 ↔ G.IsTree := by
  refine ⟨fun he => ?_, fun h => score_reflection h hm D t ht htm.le⟩
  rw [score_reflection_general G hm D t ht htm.le] at he
  have hz : 2 * (Nat.card G.edgeSet + 1 - Fintype.card V : ℤ) * (m - t) = 0 := by omega
  have h0 := (mul_eq_zero.mp hz).resolve_right (by omega)
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hG, ?_⟩
  rw [Nat.card_eq_fintype_card (α := V)]
  omega

/-- Include zero so that even an empty interval has a defined maximum. -/
def scores (m : ℤ) (D : V → ℤ) : Finset ℤ :=
  insert 0 ((Icc 0 m).image (Score m D))

/-- Integer rank for a tree with edge multiplicity m, with empty systems of rank −1. -/
def rankValue (m : ℤ) (D : V → ℤ) : ℤ :=
  (scores m D).max' ⟨0, mem_insert_self ..⟩ - 1

theorem score_zero (hm : 1 ≤ m) (D : V → ℤ) : Score m D 0 = 0 := by
  have h : shortfall (price m D) 0 = 0 :=
    sum_eq_zero fun i _ => max_eq_left (by have := price_range hm D i; omega)
  rw [Score, h, mul_zero, sub_zero]

theorem rankValue_min (m : ℤ) (D : V → ℤ) : -1 ≤ rankValue m D := by
  have := le_max' (scores m D) 0 (mem_insert_self ..)
  unfold rankValue
  omega

theorem score_le_rankValue (D : V → ℤ) (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m D t ≤ rankValue m D + 1 := by
  rw [rankValue, sub_add_cancel]
  exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨t, mem_Icc.mpr ⟨ht,htm⟩,rfl⟩))

theorem rankValue_spec (hm : 1 ≤ m) (D : V → ℤ) :
    ∃ t, 0 ≤ t ∧ t ≤ m ∧ Score m D t = rankValue m D + 1 := by
  have h : rankValue m D + 1 ∈ scores m D := by
    rw [rankValue, sub_add_cancel]
    exact max'_mem _ _
  rcases mem_insert.mp h with h0 | h'
  · exact ⟨0,le_rfl,by omega,(score_zero hm D).trans h0.symm⟩
  · obtain ⟨t,ht,he⟩ := mem_image.mp h'
    exact ⟨t,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,he⟩

/-- Link the numerical rank to the quantifiers over attacks and firing potentials. -/
theorem rankValue_iff (hG : G.IsTree) (hm : 1 ≤ m) (hr : 0 ≤ r) :
    RankGE G m D r ↔ r ≤ rankValue m D := by
  classical
  have : Nonempty V := hG.connected.nonempty
  rw [tree_rank hm hr hG]
  constructor
  · rintro ⟨t,ht,htm,hs⟩
    have := score_le_rankValue D (by omega) htm
    omega
  · intro hr'
    obtain ⟨t,ht,htm,hs⟩ := rankValue_spec hm D
    have ht' : 1 ≤ t := by
      by_contra! h
      rw [show t = 0 by omega, score_zero hm D] at hs
      omega
    exact ⟨t,ht',htm,by omega⟩

/-- The threshold formula gives graph Riemann–Roch, including empty systems. -/
theorem riemann_roch (hG : G.IsTree) (hm : 1 ≤ m) (D : V → ℤ) :
    rankValue m D - rankValue m (canonical G m - D) =
    degree D - (Fintype.card V - 1) * (m - 1) + 1 := by
  obtain ⟨t,ht,htm,h⟩ := rankValue_spec hm D
  obtain ⟨s,hs,hsm,h'⟩ := rankValue_spec hm (canonical G m - D)
  have ha := score_reflection hG hm D t ht htm
  have hb := score_reflection hG hm D (m - s) (by omega) (by omega)
  rw [sub_sub_cancel] at hb
  have hc := score_le_rankValue (t := m - t) (m := m) (canonical G m - D) (by omega) (by omega)
  have hd := score_le_rankValue (t := m - s) (m := m) D (by omega) (by omega)
  omega

/-- Every optimal threshold, including every tie, reflects to an optimal one. -/
theorem peak_reflection (hG : G.IsTree) (hm : 1 ≤ m) (D : V → ℤ)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m D t = rankValue m D + 1 ↔
      Score m (canonical G m - D) (m - t) = rankValue m (canonical G m - D) + 1 := by
  have := score_reflection hG hm D t ht htm
  have := riemann_roch hG hm D
  omega

end Bundle
