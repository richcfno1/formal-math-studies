import SlopeDefs

/-! # Sampling finitely many rows by minimizing a squared norm -/

namespace Slope

open Finset

noncomputable section

variable {α : Type} [DecidableEq α] {R : Fam α} {C A : α → Fam α} {d a : ℕ}

def gramBit (A : α → Fam α) (x : α) (b : Finset α) : ℝ :=
  if b ∈ A x then 1 else 0

def gramLoad (A : α → Fam α) (f : Fin a → α) (b : Finset α) : ℝ :=
  ∑ t, gramBit A (f t) b

theorem gram_mass (res : ∀ x, A x ⊆ R) (sz : ∀ x, (A x).card = d) (x : α) :
    (∑ b ∈ R, gramBit A x b) = (d : ℝ) := by
  unfold gramBit
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (res x), sz x]

theorem gram_change (A : α → Fam α) (f : Fin a → α) (t : Fin a)
    (j : α) (b : Finset α) :
    gramLoad A (fun u => if u = t then j else f u) b =
      gramLoad A f b - gramBit A (f t) b + gramBit A j b := by
  have he :
      (∑ u ∈ univ.erase t, gramBit A (if u = t then j else f u) b) =
        ∑ u ∈ univ.erase t, gramBit A (f u) b := by
    exact sum_congr rfl (fun u hu => by rw [ite_eq_right (mem_erase.mp hu).1])
  unfold gramLoad
  rw [← sum_erase_add _ _ (mem_univ t), he,
    ← sum_erase_add _ (fun u => gramBit A (f u) b) (mem_univ t)]
  simp only [↓reduceIte]
  ring

/-- A single exchange costs at most the sum of the two incidence values
plus the linear term in the current load. -/
theorem gram_exchange (res : ∀ x, A x ⊆ R) (sz : ∀ x, (A x).card = d)
    (f : Fin a → α)
    (opt : ∀ g : Fin a → α, (∑ b ∈ R, gramLoad A f b ^ 2) ≤
      ∑ b ∈ R, gramLoad A g b ^ 2) (t : Fin a) (j : α) :
    (∑ b ∈ R, gramLoad A f b * gramBit A (f t) b) ≤
      (∑ b ∈ R, gramLoad A f b * gramBit A j b) + d := by
  have h : (∑ b ∈ R, gramLoad A f b ^ 2) ≤ ∑ b ∈ R,
      (gramLoad A f b ^ 2 + 2 * (gramLoad A f b * gramBit A j b -
        gramLoad A f b * gramBit A (f t) b) + gramBit A (f t) b + gramBit A j b) := by
    refine (opt (fun u => if u = t then j else f u)).trans ?_
    apply sum_le_sum
    intro b _
    rw [gram_change]
    unfold gramBit
    split_ifs <;> nlinarith
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, gram_mass res sz] at h
  linarith

theorem gram_overlap (sub : ∀ x, A x ⊆ C x) (mem : ∀ x, ∀ b ∈ A x, x ∈ b)
    (R : Fam α) (x j : α) :
    (∑ b ∈ R, gramBit A x b * gramBit A j b) ≤ (degree (C x) j : ℝ) := by
  let S := R.filter fun b => b ∈ A x ∧ b ∈ A j
  have hsub : S ⊆ (C x).filter fun b => j ∈ b := by
    intro b hb
    obtain ⟨hbx, hbj⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨sub x hbx, mem j b hbj⟩
  have hval : (∑ b ∈ R, gramBit A x b * gramBit A j b) = (S.card : ℝ) := by
    unfold S
    rw [← sum_boole]
    apply sum_congr rfl
    intro b _
    unfold gramBit
    by_cases hx : b ∈ A x <;> by_cases hj : b ∈ A j <;> simp [hx, hj]
  rw [hval]
  exact Nat.cast_le.mpr (card_le_card hsub)

/-- A single sample sequence controls all target columns simultaneously. -/
theorem gram {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]
    {R : Fam α} {C A : α → Fam α} {d : ℕ}
    (sub : ∀ x, A x ⊆ C x) (res : ∀ x, A x ⊆ R) (sz : ∀ x, (A x).card = d)
    (mem : ∀ x, ∀ b ∈ A x, x ∈ b) (a : ℕ) (ha : 0 < a) :
    ∃ f : Fin a → α, ∀ j : α, (a : ℝ) * (d : ℝ)^2 ≤
      R.card * ((∑ t, (degree (C (f t)) j : ℝ)) + d) := by
  obtain ⟨f, _, hf⟩ := exists_min_image (univ : Finset (Fin a → α))
    (fun g => ∑ b ∈ R, gramLoad A g b ^ 2) univ_nonempty
  have opt := fun g => hf g (mem_univ g)
  refine ⟨f, fun j => ?_⟩
  have hcs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (gramLoad A f)
  have htotal : (∑ b ∈ R, gramLoad A f b) = (a : ℝ) * d := by
    unfold gramLoad
    rw [sum_comm]
    simp only [gram_mass res sz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, htotal] at hcs
  have hover : (∑ b ∈ R, gramLoad A f b * gramBit A j b) ≤
      ∑ t, (degree (C (f t)) j : ℝ) := by
    simp only [gramLoad, sum_mul]
    rw [sum_comm]
    exact sum_le_sum fun t _ => gram_overlap sub mem R (f t) j
  have henergy : (∑ b ∈ R, gramLoad A f b ^ 2) ≤
      (a : ℝ) * ((∑ t, (degree (C (f t)) j : ℝ)) + d) := by
    calc
      _ = ∑ t, ∑ b ∈ R, gramLoad A f b * gramBit A (f t) b := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        rw [← mul_sum, sq]
        rfl
      _ ≤ ∑ _t : Fin a, ((∑ t, (degree (C (f t)) j : ℝ)) + d) := by
        exact sum_le_sum fun t _ =>
          (gram_exchange res sz f opt t j).trans (add_le_add_left hover _)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0 : ℝ) < a)
  calc
    _ = ((a : ℝ) * d)^2 := by ring
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg R.card)
    _ = _ := by ring

end

end Slope
