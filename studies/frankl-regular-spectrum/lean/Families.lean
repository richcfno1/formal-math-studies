import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Products and the addition of all one-point complements. -/
open Finset

namespace Spectrum

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def degree (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun S => x ∈ S)).card

/-- The ambient type is the support. The minimum omission count is r.
The flag u also requires equal counts when true. -/
structure Profile (u : Bool) (F : Finset (Finset α)) (r : ℕ) : Prop where
  top : univ ∈ F
  closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
  lower : ∀ x : α, r ≤ (F.filter (fun S => x ∉ S)).card
  hit : ∃ x : α, (F.filter (fun S => x ∉ S)).card = r
  equal : u = true → ∀ x : α, (F.filter (fun S => x ∉ S)).card = r

def Cofull (F : Finset (Finset α)) : Prop := ∀ x : α, univ.erase x ∈ F

def Separating (F : Finset (Finset α)) : Prop :=
  ∀ x y : α, x ≠ y → ∃ S ∈ F, x ∉ S ∧ y ∈ S

variable {u : Bool} {r : ℕ} {F : Finset (Finset α)}

theorem Cofull.separating (h : Cofull F) : Separating F := by
  intro x y hxy
  exact ⟨_, h x, notMem_erase _ _, mem_erase.mpr ⟨Ne.symm hxy, mem_univ _⟩⟩

abbrev Regular := @Profile α _ _ true

theorem Profile.count (h : Profile true F r) (x : α) : degree F x + r = F.card := by
  unfold degree
  rw [← h.equal rfl x]
  exact card_filter_add_card_filter_not _

theorem Profile.positive (h : Profile u F r) (x : α) : 0 < degree F x := by
  exact card_pos.mpr ⟨univ, mem_filter.mpr ⟨h.top, mem_univ x⟩⟩

def square (F : Finset (Finset α)) : Finset (Finset (α ⊕ α)) :=
  (F ×ˢ F).image (fun z => z.1.disjSum z.2)

omit [Fintype α] [DecidableEq α] in
theorem join_inj :
    Function.Injective (fun z : Finset α × Finset α => z.1.disjSum z.2) := by
  intro s t h
  exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2

omit [Fintype α] in
theorem square_card (F : Finset (Finset α)) : (square F).card = F.card * F.card := by
  rw [square, card_image_of_injective _ join_inj, card_product]

theorem Profile.square (h : Profile u F r) : Profile u (Spectrum.square F) (r * F.card) := by
  have om (x : α ⊕ α) :
      ((Spectrum.square F).filter (fun S => x ∉ S)).card =
        (F.filter (fun S => Sum.elim id id x ∉ S)).card * F.card := by
    rw [Spectrum.square, filter_image, card_image_of_injective _ join_inj]
    cases x with
    | inl x =>
      simp only [inl_mem_disjSum, filter_product_left (fun A : Finset α => x ∉ A), card_product]
      rfl
    | inr x =>
      simp only [inr_mem_disjSum, filter_product_right (fun A : Finset α => x ∉ A), card_product]
      exact Nat.mul_comm _ _
  constructor
  · refine mem_image.mpr ⟨(univ, univ), mem_product.mpr ⟨h.top, h.top⟩, ?_⟩
    ext x
    cases x <;> simp
  · intro A hA B hB
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hA
    obtain ⟨⟨c,d⟩, hcd, rfl⟩ := mem_image.mp hB
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    refine mem_image.mpr ⟨(a ∪ c,b ∪ d), mem_product.mpr
      ⟨h.closed a ha c hc, h.closed b hb d hd⟩, ?_⟩
    ext x
    cases x <;> simp
  · intro x
    rw [om]
    exact Nat.mul_le_mul_right _ (h.lower _)
  · obtain ⟨x,hx⟩ := h.hit
    refine ⟨Sum.inl x, ?_⟩
    rw [om]
    exact congrArg (· * F.card) hx
  · intro hu x
    rw [om,h.equal hu]

/-- Pull a row back along the map from new points to old points. -/
def liftRow (π : β → α) (S : Finset α) : Finset β :=
  univ.filter (fun b => π b ∈ S)

def pad (π : β → α) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.image (liftRow π) ∪ univ.image (fun x : β => univ.erase x)

omit [Fintype α] [DecidableEq β] in
@[simp] theorem mem_lift (π : β → α) (S : Finset α) (x : β) :
    x ∈ liftRow π S ↔ π x ∈ S := by simp [liftRow]

omit [Fintype α] [DecidableEq β] in
theorem lift_inj {π : β → α} (hs : Function.Surjective π) :
    Function.Injective (liftRow π) := by
  intro A B h
  ext x
  obtain ⟨y,rfl⟩ := hs x
  rw [← mem_lift π A y, h, mem_lift]

omit [Fintype α] in
theorem separate_rows {π : β → α} (ht : ∀ y, ∃ z, z ≠ y ∧ π z = π y) :
    Disjoint (F.image (liftRow π)) (univ.image (fun x : β => univ.erase x)) := by
  rw [disjoint_left]
  intro S hS hT
  obtain ⟨A, _, rfl⟩ := mem_image.mp hS
  obtain ⟨y, _, hy⟩ := mem_image.mp hT
  obtain ⟨z,hz,he⟩ := ht y
  have hm : z ∈ liftRow π A := by rw [← hy]; exact mem_erase.mpr ⟨hz, mem_univ z⟩
  have hn : y ∈ liftRow π A := by rw [mem_lift, ← he, ← mem_lift]; exact hm
  rw [← hy] at hn
  exact notMem_erase _ _ hn

omit [Fintype α] in
theorem pad_card {π : β → α} (hs : Function.Surjective π)
    (ht : ∀ y, ∃ z, z ≠ y ∧ π z = π y) :
    (pad π F).card = F.card + Fintype.card β := by
  rw [pad, card_union_of_disjoint (separate_rows ht), card_image_of_injective _ (lift_inj hs),
    card_image_of_injOn (erase_injOn univ), card_univ]

omit [Fintype α] in
theorem pad_cofull (π : β → α) : Cofull (pad π F) :=
  fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x))

omit [Fintype α] in
theorem pad_omissions {π : β → α} (hs : Function.Surjective π)
    (ht : ∀ y, ∃ z, z ≠ y ∧ π z = π y) (F : Finset (Finset α)) (x : β) :
    ((pad π F).filter (fun S => x ∉ S)).card =
      (F.filter (fun S => π x ∉ S)).card + 1 := by
  rw [pad, filter_union, card_union_of_disjoint
    ((separate_rows ht).mono (filter_subset _ _) (filter_subset _ _)),
    filter_image, card_image_of_injective _ (lift_inj hs), filter_image]
  simp only [mem_lift, mem_erase, mem_univ, and_true, not_not,
    filter_eq, ite_true, image_singleton, card_singleton]

theorem Profile.pad {π : β → α} (h : Profile u F r) (hs : Function.Surjective π)
    (ht : ∀ y, ∃ z, z ≠ y ∧ π z = π y) : Profile u (Spectrum.pad π F) (r + 1) := by
  have hu : univ ∈ Spectrum.pad π F := by
    refine mem_union_left _ (mem_image.mpr ⟨univ, h.top, ?_⟩)
    ext
    simp
  have aux (S : Finset β) (y : β) : S ∪ univ.erase y ∈ Spectrum.pad π F := by
    by_cases hy : y ∈ S
    · have he : S ∪ univ.erase y = univ := by
        ext z
        by_cases hz : z = y
        · simp [hz,hy]
        · simp [hz]
      rw [he]
      exact hu
    · rw [union_eq_right.mpr (show S ⊆ univ.erase y from
        fun z hz => mem_erase.mpr ⟨fun e => hy (e ▸ hz), mem_univ z⟩)]
      exact pad_cofull π y
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB
    rcases mem_union.mp hB with hB|hB
    · rcases mem_union.mp hA with hA|hA
      · obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hB
        refine mem_union_left _ (mem_image.mpr ⟨_, h.closed _ hS _ hT, ?_⟩)
        ext
        simp
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hA
        rw [union_comm]
        exact aux B x
    · obtain ⟨y, _, rfl⟩ := mem_image.mp hB
      exact aux A y
  · intro x
    rw [pad_omissions hs ht]
    exact Nat.add_le_add_right (h.lower _) _
  · obtain ⟨x,hx⟩ := h.hit
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨y,by rw [pad_omissions hs ht,hx]⟩
  · intro he x
    rw [pad_omissions hs ht,h.equal he]

end Spectrum
