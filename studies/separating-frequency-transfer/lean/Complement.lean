import SlopeDefs

/-! # The complement correspondence for column bounds -/

namespace Slope

open Finset

variable {α : Type} [DecidableEq α]

def UC (F : Fam α) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def Universal (c : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (F : Fam α),
    UC F → 2 ≤ F.card → ∃ x : α, c * F.card ≤ (degree F x : ℝ)

theorem universal_zero : Universal 0 := by
  intro α _ _ hα F _ _
  obtain ⟨x⟩ := hα
  exact ⟨x, by rw [zero_mul]; exact Nat.cast_nonneg _⟩

variable [Fintype α]

def dualRows (F : Fam α) : Fam α :=
  F.image fun b => bᶜ

theorem dualRows_card (F : Fam α) : (dualRows F).card = F.card :=
  card_image_of_injective F compl_injective

theorem dualRows_degree (F : Fam α) (x : α) :
    degree F x + degree (dualRows F) x = F.card := by
  unfold degree dualRows
  rw [filter_image, card_image_of_injective _ compl_injective]
  simp only [mem_compl]
  exact card_filter_add_card_filter_not (fun b => x ∈ b)

theorem dualRows_union {B : Fam α} (h : IC B) : UC (dualRows B) := by
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨x ∩ y, h x hx y hy, Finset.compl_inter x y⟩

theorem dualRows_inter {F : Fam α} (h : UC F) : IC (dualRows F) := by
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨x ∪ y, h x hx y hy, Finset.compl_union x y⟩

theorem dualRows_separated {F : Fam α} (h : Separated F) : Separated (dualRows F) := by
  intro x y he
  apply h
  ext b
  by_cases hb : b ∈ F
  · have hc : bᶜ ∈ dualRows F := mem_image.mpr ⟨b, hb, rfl⟩
    have heq := congrArg (fun S : Fam α => bᶜ ∈ S) he
    simp only [mem_filter, hc, true_and, mem_compl, eq_iff_iff, not_iff_not] at heq
    simpa only [mem_filter, hb, true_and] using heq
  · simp only [mem_filter, hb, false_and]

theorem cap_of_universal {c : ℝ} (hc : Universal c) : Cap (1 - c) := by
  intro α _ _ _ B hB hcard
  obtain ⟨x, hx⟩ := hc α (dualRows B) (dualRows_union hB)
    (by rw [dualRows_card]; exact hcard)
  rw [dualRows_card] at hx
  have he : (degree B x : ℝ) + degree (dualRows B) x = B.card := by
    rw [← Nat.cast_add, dualRows_degree]
  exact ⟨x, by linarith⟩

theorem complement_data {α : Type} [Fintype α] [DecidableEq α] {F : Fam α} {h : ℕ}
    (uc : UC F) (top : univ ∈ F) (sep : Separated F)
    (avoid : ∀ x, degree F x + h ≤ F.card) :
    ∃ B : Fam α, B.card = F.card ∧ IC B ∧ ∅ ∈ B ∧ Separated B ∧
      ∀ x, h ≤ degree B x := by
  refine ⟨dualRows F, dualRows_card F, dualRows_inter uc,
    mem_image.mpr ⟨univ, top, Finset.compl_univ⟩, dualRows_separated sep, ?_⟩
  intro x
  have := dualRows_degree F x
  have := avoid x
  omega

/-- The full two-dimensional cube satisfies all the hypotheses with h = 2. -/
theorem complement_sanity :
    let F : Fam (Fin 2) := (univ : Finset (Fin 2)).powerset
    UC F ∧ univ ∈ F ∧ Separated F ∧ ∀ x, degree F x + 2 ≤ F.card := by
  dsimp only [UC, Separated, Function.Injective, degree]
  decide

end Slope
