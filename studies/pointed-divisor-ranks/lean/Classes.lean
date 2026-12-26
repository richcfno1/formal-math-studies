import Firing
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Card

open Finset

namespace Bundle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D D' : V → ℤ} {m r : ℤ}

theorem equivalent_iff (hm : 1 ≤ m) (hG : G.IsTree) :
    Equivalent G m D D' ↔ degree D = degree D' ∧ price m D = price m D' := by
  constructor
  · rintro ⟨f,hf⟩
    constructor
    · simp only [degree, hf, sum_add_distrib, ← mul_sum, lap_sum, mul_zero, add_zero]
    · funext i
      simp [price, hf]
  · rintro ⟨hd,hp⟩
    have hq : quota m D = quota m D' := by
      rw [degree_eq m D, degree_eq m D', hp] at hd
      have : m * (quota m D - 1) = m * (quota m D' - 1) := by omega
      have he := mul_left_cancel₀ (by omega : m ≠ 0) this
      omega
    have hz : degree (quot m D' - quot m D) = 0 := by
      rw [degree_sub]
      unfold quota at hq
      omega
    obtain ⟨f,hf⟩ := tree_lap hG _ hz
    refine ⟨f, fun i => ?_⟩
    have h := decompose m D i
    rw [hp] at h
    rw [hf, Pi.sub_apply, mul_sub]
    linarith [decompose m D' i]

theorem rank_equiv (h : Equivalent G m D D') :
    RankGE G m D r ↔ RankGE G m D' r := by
  obtain ⟨f,hf⟩ := h
  constructor
  · intro hr E he hd
    obtain ⟨g,hg⟩ := hr E he hd
    refine ⟨g - f, fun i => ?_⟩
    rw [lap_sub, Pi.sub_apply, hf, mul_sub]
    linarith [hg i]
  · intro hr E he hd
    obtain ⟨g,hg⟩ := hr E he hd
    refine ⟨f + g, fun i => ?_⟩
    rw [lap_add, Pi.add_apply, mul_add, ← add_assoc, ← hf]
    exact hg i

/-- Realizable price vectors at fixed degree. -/
abbrev Prices (V : Type) [Fintype V] (m d : ℤ) :=
  {c : V → ℤ // ∃ D, degree D = d ∧ price m D = c}

variable {d : ℤ}

theorem prices_range (hm : 1 ≤ m) (c : Prices V m d) (i : V) :
    1 ≤ c.val i ∧ c.val i ≤ m := by
  obtain ⟨D,-,h⟩ := c.property
  rw [← h]
  exact price_range hm D i

/-- The coordinate at the omitted vertex is forced by the degree modulo m. -/
theorem prices_ext (hm : 1 ≤ m) (w : V) (c c' : Prices V m d)
    (he : ∀ i, i ≠ w → c.val i = c'.val i) : c = c' := by
  have h : degree (c.val - c'.val) = c.val w - c'.val w := by
    unfold degree
    apply sum_eq_single_of_mem w (mem_univ _)
    intro i _ hi
    rw [Pi.sub_apply, he i hi, sub_self]
  rw [degree_sub] at h
  obtain ⟨D,hd,hp⟩ := c.property
  obtain ⟨D',hd',hp'⟩ := c'.property
  rw [degree_eq m D, hp] at hd
  rw [degree_eq m D', hp'] at hd'
  apply Subtype.ext
  funext i
  by_cases hi : i = w
  · subst i
    have hmul : c.val w - c'.val w = m * (quota m D' - quota m D) := by
      linarith
    obtain ⟨h₁,h₂⟩ := prices_range hm c w
    obtain ⟨h₃,h₄⟩ := prices_range hm c' w
    rcases lt_trichotomy (quota m D') (quota m D) with hq | hq | hq
    · have := mul_le_mul_of_nonneg_left
        (by omega : quota m D' - quota m D ≤ -1) (show 0 ≤ m by omega)
      linarith
    · rw [hq, sub_self, mul_zero] at hmul
      omega
    · have := mul_le_mul_of_nonneg_left
        (by omega : 1 ≤ quota m D' - quota m D) (show 0 ≤ m by omega)
      linarith
  · exact he i hi

/-- Delete one coordinate, returning zero-based residues. -/
def forgetPrice (hm : 1 ≤ m) (w : V) (c : Prices V m d) (i : {j : V // j ≠ w}) :
    Fin m.toNat :=
  ⟨(c.val i - 1).toNat, by have := prices_range hm c i; omega⟩

theorem forget_bijective (hm : 1 ≤ m) (w : V) (d : ℤ) :
    Function.Bijective (forgetPrice (d := d) hm w) := by
  classical
  constructor
  · intro c c' h
    apply prices_ext hm w
    intro i hi
    have he := congrArg Fin.val (congrFun h ⟨i,hi⟩)
    change (c.val i - 1).toNat = (c'.val i - 1).toNat at he
    have := prices_range hm c i
    have := prices_range hm c' i
    omega
  · intro y
    let A : V → ℤ := fun i => if hi : i = w then 0 else (y ⟨i,hi⟩).val
    let D := A + fun i => (d - degree A) * unitAt w i
    have hd : degree D = d := by
      rw [degree_add, degree_scale, degree_unit, mul_one]
      omega
    refine ⟨⟨price m D, D, hd, rfl⟩, ?_⟩
    funext i
    apply Fin.ext
    have hi : D i.val = y i := by
      simp [D, A, unitAt, i.property]
    change (price m D i.val - 1).toNat = (y i).val
    rw [price, hi, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem price_count [Nonempty V] (hm : 1 ≤ m) (d : ℤ) :
    Nat.card (Prices V m d) = m.toNat ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  rw [Nat.card_congr (Equiv.ofBijective _ (forget_bijective hm w d)), Nat.card_fun]
  have hcard : Fintype.card {j : V // j ≠ w} = Fintype.card V - 1 := by
    simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, hcard]

end Bundle
