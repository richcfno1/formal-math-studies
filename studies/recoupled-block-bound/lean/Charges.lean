import BlockDefs

/-! # Allocating information to coordinates of finite observations -/

namespace BlockBound

open Finset

noncomputable section

variable {Ω A : Type} [Fintype Ω] [DecidableEq A]

def charge_cell (f : Ω → A) (x : Ω) : ℝ := count f (f x)

theorem charge_pos (f : Ω → A) (x : Ω) : 0 < charge_cell f x := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

theorem charge_expand (f : Ω → A) (x : Ω) :
    charge_cell f x = ∑ y, if f y = f x then (1 : ℝ) else 0 := by
  rw [sum_boole]
  rfl

/-- The common cell of two refinements is contained in one joint cell.
Its sum of reciprocal joint cell sizes is at most one. -/
theorem charge_cell_bound (s t u q : Ω → A)
    (ht : ∀ x y, t x = t y → s x = s y)
    (hu : ∀ x y, u x = u y → s x = s y)
    (hq : ∀ x y, t x = t y → u x = u y → q x = q y)
    (y z : Ω) :
    (∑ x, if t y = t x ∧ u z = u x then (charge_cell q x)⁻¹ else 0) ≤
      if s z = s y then 1 else 0 := by
  let V := univ.filter fun x => t y = t x ∧ u z = u x
  rw [← sum_filter]
  change (∑ x ∈ V, (charge_cell q x)⁻¹) ≤ _
  by_cases hn : V.Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨ha₁, ha₂⟩ := (mem_filter.mp ha).2
    rw [ite_eq_left ((hu z a ha₂).trans (ht y a ha₁).symm)]
    have hc (x) (hx : x ∈ V) : q x = q a := by
      obtain ⟨hx₁, hx₂⟩ := (mem_filter.mp hx).2
      exact hq x a (hx₁.symm.trans ha₁) (hx₂.symm.trans ha₂)
    have hsub : V ⊆ univ.filter fun x => q x = q a :=
      fun x hx => mem_filter.mpr ⟨mem_univ _, hc x hx⟩
    have hle : (V.card : ℝ) ≤ charge_cell q a := Nat.cast_le.mpr (card_le_card hsub)
    calc
      _ = ∑ _x ∈ V, (charge_cell q a)⁻¹ := by
        apply sum_congr rfl
        intro x hx
        unfold charge_cell
        rw [hc x hx]
      _ = (V.card : ℝ) / charge_cell q a := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (charge_pos q a)).mpr hle
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    split <;> norm_num

/-- Expand both cell sizes and exchange the order of the three sums. -/
theorem charge_ratio (s t u q : Ω → A)
    (ht : ∀ x y, t x = t y → s x = s y)
    (hu : ∀ x y, u x = u y → s x = s y)
    (hq : ∀ x y, t x = t y → u x = u y → q x = q y) :
    (∑ x, charge_cell t x * charge_cell u x / (charge_cell s x * charge_cell q x)) ≤
      ∑ _x : Ω, (1 : ℝ) := by
  let L (x y z : Ω) := if t y = t x ∧ u z = u x then (charge_cell q x)⁻¹ else 0
  have hx (x : Ω) : charge_cell t x * charge_cell u x /
      (charge_cell s x * charge_cell q x) =
      ∑ y, ∑ z, L x y z * (charge_cell s y)⁻¹ := by
    rw [charge_expand t, charge_expand u, div_eq_mul_inv, mul_inv_rev]
    simp only [sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro z _
    by_cases hy : t y = t x
    · have hs : charge_cell s y = charge_cell s x := by
        unfold charge_cell
        rw [ht y x hy]
      by_cases hz : u z = u x <;> simp [L, hy, hs, hz]
    · simp [L, hy]
  simp_rw [hx]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [sum_comm]
  calc
    _ ≤ ∑ z, (if s z = s y then 1 else 0) * (charge_cell s y)⁻¹ := by
      apply sum_le_sum
      intro z _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (charge_cell_bound s t u q ht hu hq y z)
        (inv_nonneg.mpr (charge_pos s y).le)
    _ = 1 := by
      rw [← sum_mul, ← charge_expand, mul_inv_cancel₀ (charge_pos s y).ne']

/-- Diminishing returns for two refinements of a finite observation. -/
theorem charge_refine (s t u q : Ω → A)
    (ht : ∀ x y, t x = t y → s x = s y)
    (hu : ∀ x y, u x = u y → s x = s y)
    (hq : ∀ x y, t x = t y → u x = u y → q x = q y) :
    info q - info t ≤ info u - info s := by
  have hr := charge_ratio s t u q ht hu hq
  have hl : (∑ x, ((Real.log (charge_cell t x) + Real.log (charge_cell u x)) -
      (Real.log (charge_cell s x) + Real.log (charge_cell q x)))) ≤ 0 := by
    refine le_trans ?_ (sub_nonpos.mpr hr)
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    have htu := mul_pos (charge_pos t x) (charge_pos u x)
    have hsq := mul_pos (charge_pos s x) (charge_pos q x)
    rw [← Real.log_mul (charge_pos t x).ne' (charge_pos u x).ne',
        ← Real.log_mul (charge_pos s x).ne' (charge_pos q x).ne',
        ← Real.log_div htu.ne' hsq.ne']
    exact Real.log_le_sub_one_of_pos (div_pos htu hsq)
  simp only [sum_sub_distrib, sum_add_distrib, charge_cell] at hl
  unfold info mean
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [sum_sub_distrib]
  linarith

theorem charge_mono (s t : Ω → A)
    (ht : ∀ x y, t x = t y → s x = s y) : info s ≤ info t := by
  unfold info mean
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro x _
  apply sub_le_sub_left
  apply Real.log_le_log (charge_pos t x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, ht y x (mem_filter.mp hy).2⟩

variable {I : Type} [DecidableEq I]

omit [DecidableEq A] in
theorem charge_eq (s : Finset I) (x y : I → A) :
    see s x = see s y ↔ ∀ i ∈ s, x i = y i := by
  constructor
  · intro h i hi
    simpa [see, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simp [see, hi, h i hi]
    · simp [see, hi]

omit [DecidableEq A] [Fintype Ω] in
theorem charge_restrict (f : Ω → I → A) {s t : Finset I} (h : s ⊆ t)
    (x y : Ω) (he : see t (f x) = see t (f y)) :
    see s (f x) = see s (f y) :=
  (charge_eq _ _ _).mpr fun i hi => (charge_eq _ _ _).mp he i (h hi)

theorem charge_decrease [Fintype I] (f : Ω → I → A) (s t : Finset I) (i : I) (h : s ⊆ t) :
    info (fun x => see (insert i t) (f x)) - info (fun x => see t (f x)) ≤
    info (fun x => see (insert i s) (f x)) - info (fun x => see s (f x)) := by
  refine charge_refine _ _ _ _ (charge_restrict f h)
    (charge_restrict f (subset_insert i s)) ?_
  intro x y ht hu
  apply (charge_eq _ _ _).mpr
  intro k hk
  rcases mem_insert.mp hk with rfl | hk'
  · exact (charge_eq _ _ _).mp hu k (mem_insert_self _ _)
  · exact (charge_eq _ _ _).mp ht k hk'

/-- Greedy marginal increments of a normalized monotone submodular function. -/
theorem charge_greedy (H : Finset I → ℝ) (h0 : H ∅ = 0)
    (hm : ∀ t : Finset I, ∀ i, H t ≤ H (insert i t))
    (hd : ∀ s t : Finset I, ∀ i, s ⊆ t →
      H (insert i t) - H t ≤ H (insert i s) - H s) (t : Finset I) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ t, w i) = H t ∧
      ∀ s ⊆ t, (∑ i ∈ s, w i) ≤ H s := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp [h0], ?_⟩
    intro s hs
    rw [subset_empty.mp hs]
    simp [h0]
  | @insert i t hi ih =>
    obtain ⟨w, hw, he, hb⟩ := ih
    let v (k : I) := if k = i then H (insert i t) - H t else w k
    have hv : v i = H (insert i t) - H t := by simp [v]
    have hvw (s : Finset I) (hs : i ∉ s) : ∑ k ∈ s, v k = ∑ k ∈ s, w k := by
      apply sum_congr rfl
      intro k hk
      have hki : k ≠ i := fun h => hs (h ▸ hk)
      simp [v, hki]
    refine ⟨v, ?_, ?_, ?_⟩
    · intro k
      unfold v
      split
      · exact sub_nonneg.mpr (hm t i)
      · exact hw k
    · rw [sum_insert hi, hv, hvw t hi, he]
      ring
    · intro s hs
      have hs' := subset_insert_iff.mp hs
      by_cases h : i ∈ s
      · have hd' := hd (s.erase i) t i hs'
        rw [insert_erase h] at hd'
        rw [← sum_erase_add s v h, hv, hvw _ (notMem_erase _ _)]
        linarith [hb _ hs']
      · rw [erase_eq_of_notMem h] at hs'
        rw [hvw _ h]
        exact hb _ hs'

theorem charge_empty [Fintype I] (f : Ω → I → A) :
    info (fun x => see ∅ (f x)) = 0 := by
  have hc (x : Ω) : count (fun y => see ∅ (f y)) (see ∅ (f x)) = Fintype.card Ω := by
    have he (y : Ω) : see ∅ (f y) = see ∅ (f x) := (charge_eq _ _ _).mpr (by simp)
    unfold count
    simp [he]
  unfold info mean
  simp [hc]

theorem charge_full [Fintype I] (f : Ω → I → A) :
    info (fun x => see univ (f x)) = info f := by
  have hc (x : Ω) : count (fun y => see univ (f y)) (see univ (f x)) = count f (f x) := by
    unfold count
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, charge_eq, true_implies]
    exact funext_iff.symm
  unfold info mean
  simp only [hc]

theorem charges {Ω I A : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]
    [DecidableEq I] [DecidableEq A] (f : Ω → I → A) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = info f ∧
      ∀ s : Finset I, (∑ i ∈ s, w i) ≤ info (fun x => see s (f x)) := by
  obtain ⟨w, hw, he, hb⟩ := charge_greedy (fun s => info (fun x => see s (f x)))
    (charge_empty f)
    (fun s i => charge_mono _ _ (charge_restrict f (subset_insert i s)))
    (charge_decrease f) univ
  rw [charge_full f] at he
  exact ⟨w, hw, he, fun s => hb s (subset_univ _)⟩

end

end BlockBound
