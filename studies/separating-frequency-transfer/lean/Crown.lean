import Complement

/-! # Repeating columns and adjoining all complements of singletons -/

namespace Slope

open Finset

variable {α β : Type} [DecidableEq α] [Fintype β]

def copyRow (π : β → α) (s : Finset α) : Finset β :=
  univ.filter fun y => π y ∈ s

theorem mem_copyRow (π : β → α) (s : Finset α) (y : β) :
    y ∈ copyRow π s ↔ π y ∈ s := by
  simp only [copyRow, mem_filter, mem_univ, true_and]

theorem copyRow_injective {π : β → α}
    (fib : ∀ x, 2 ≤ (univ.filter fun y => π y = x).card) :
    Function.Injective (copyRow π) := by
  intro s t he
  ext x
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (fib x))
  rw [← (mem_filter.mp hy).2, ← mem_copyRow, he, mem_copyRow]

variable [DecidableEq β]

def crown (π : β → α) (F : Fam α) : Fam β :=
  F.image (copyRow π) ∪ univ.image (univ : Finset β).erase

theorem crown_erased (π : β → α) (F : Fam α) (y : β) :
    univ.erase y ∈ crown π F :=
  mem_union.mpr (.inr (mem_image.mpr ⟨y, mem_univ y, rfl⟩))

theorem crown_separated (π : β → α) (F : Fam α) :
    Separated (crown π F) := by
  intro x y he
  by_contra hne
  change (crown π F).filter (fun b => x ∈ b) = (crown π F).filter (fun b => y ∈ b) at he
  have hx : univ.erase y ∈ (crown π F).filter (fun b => x ∈ b) :=
    mem_filter.mpr ⟨crown_erased π F y, mem_erase.mpr ⟨hne, mem_univ x⟩⟩
  have hy : univ.erase y ∈ (crown π F).filter (fun b => y ∈ b) := he ▸ hx
  exact notMem_erase y univ (mem_filter.mp hy).2

theorem crown_disjoint {π : β → α} (F : Fam α)
    (fib : ∀ x, 2 ≤ (univ.filter fun y => π y = x).card) :
    Disjoint (F.image (copyRow π)) (univ.image (univ : Finset β).erase) := by
  apply disjoint_left.mpr
  intro b hb hb'
  obtain ⟨s, _, rfl⟩ := mem_image.mp hb
  obtain ⟨x, _, he⟩ := mem_image.mp hb'
  have hx : π x ∉ s := by
    rw [← mem_copyRow, ← he]
    exact notMem_erase _ _
  have hsub : (univ.filter fun y => π y = π x) ⊆ {x} := by
    intro y hy
    apply mem_singleton.mpr
    by_contra hn
    have hm : y ∈ univ.erase x := mem_erase.mpr ⟨hn, mem_univ _⟩
    rw [he, mem_copyRow, (mem_filter.mp hy).2] at hm
    exact hx hm
  have hle := card_le_card hsub
  rw [card_singleton] at hle
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((fib _).trans hle)

theorem erase_univ_injective : Function.Injective (univ : Finset β).erase :=
  fun _ _ he => (erase_inj univ (mem_univ _)).mp he

theorem crown_card {π : β → α} (F : Fam α)
    (fib : ∀ x, 2 ≤ (univ.filter fun y => π y = x).card) :
    (crown π F).card = F.card + Fintype.card β := by
  unfold crown
  rw [card_union_of_disjoint (crown_disjoint F fib),
    card_image_of_injective _ (copyRow_injective fib),
    card_image_of_injective _ erase_univ_injective, card_univ]

theorem crown_degree [Nonempty β] {π : β → α} (F : Fam α)
    (fib : ∀ x, 2 ≤ (univ.filter fun y => π y = x).card) (y : β) :
    degree (crown π F) y = degree F (π y) + Fintype.card β - 1 := by
  unfold degree crown
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (crown_disjoint F fib)),
    filter_image, card_image_of_injective _ (copyRow_injective fib),
    filter_image, card_image_of_injective _ erase_univ_injective]
  simp only [mem_copyRow, mem_erase, mem_univ, and_true]
  rw [filter_ne, card_erase_of_mem (mem_univ y), card_univ]
  have hpos : 0 < Fintype.card β := Fintype.card_pos
  omega

theorem crown_union_erased {π : β → α} {F : Fam α} (ht : univ ∈ crown π F)
    (s : Finset β) (x : β) : s ∪ univ.erase x ∈ crown π F := by
  by_cases hx : x ∈ s
  · have he : s ∪ univ.erase x = univ := by
      apply eq_univ_of_forall
      intro y
      by_cases hy : y = x
      · exact mem_union.mpr (.inl (hy.symm ▸ hx))
      · exact mem_union.mpr (.inr (mem_erase.mpr ⟨hy, mem_univ y⟩))
    exact he.symm ▸ ht
  · have hs : s ⊆ univ.erase x := fun y hy =>
      mem_erase.mpr ⟨fun he => hx (he ▸ hy), mem_univ y⟩
    rw [union_eq_right.mpr hs]
    exact crown_erased π F x

theorem crown_union {π : β → α} {F : Fam α} (uc : UC F) (ht : univ ∈ crown π F) :
    UC (crown π F) := by
  intro u hu v hv
  rcases mem_union.mp hu with hu | hu
  · rcases mem_union.mp hv with hv | hv
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      obtain ⟨t, ht', rfl⟩ := mem_image.mp hv
      refine mem_union.mpr (.inl (mem_image.mpr ⟨s ∪ t, uc s hs t ht', ?_⟩))
      ext y
      simp only [mem_copyRow, mem_union]
    · obtain ⟨y, _, rfl⟩ := mem_image.mp hv
      exact crown_union_erased ht _ _
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    rw [union_comm]
    exact crown_union_erased ht _ _

variable [Fintype α]

theorem crown_top (π : β → α) {F : Fam α} (top : univ ∈ F) :
    univ ∈ crown π F := by
  refine mem_union.mpr (.inl (mem_image.mpr ⟨univ, top, ?_⟩))
  exact eq_univ_of_forall fun y => (mem_copyRow π _ _).mpr (mem_univ _)

/-- Exact parameters of the construction for any map with fibers of size at least two. -/
theorem crown_data [Nonempty β] {F : Fam α} (uc : UC F) (top : univ ∈ F)
    (π : β → α) (fib : ∀ x, 2 ≤ (univ.filter fun y => π y = x).card) :
    Separated (crown π F) ∧ (crown π F).card = F.card + Fintype.card β ∧
    UC (crown π F) ∧ univ ∈ crown π F ∧
    ∀ y, degree (crown π F) y = degree F (π y) + Fintype.card β - 1 :=
  ⟨crown_separated π F, crown_card F fib, crown_union uc (crown_top π top),
    crown_top π top, crown_degree F fib⟩

omit [DecidableEq β] in
/-- Assign two distinct copies per source point before assigning any surplus points. -/
theorem copy_map [Nonempty α] (size : 2 * Fintype.card α ≤ Fintype.card β) :
    ∃ π : β → α, ∀ x, 2 ≤ (univ.filter fun y => π y = x).card := by
  have hcard : Fintype.card (α × Bool) ≤ Fintype.card β := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
    exact size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let π : β → α := fun y => (Function.invFun e y).1
  have hπ (x : α) (b : Bool) : π (e (x, b)) = x := by
    unfold π
    rw [Function.leftInverse_invFun e.injective]
  refine ⟨π, fun x => one_lt_card.mpr ?_⟩
  refine ⟨e (x, false), mem_filter.mpr ⟨mem_univ _, hπ x false⟩,
    e (x, true), mem_filter.mpr ⟨mem_univ _, hπ x true⟩, ?_⟩
  intro he
  exact Bool.false_ne_true (congrArg Prod.snd (e.injective he))

theorem crown_bound [Nonempty α] [Nonempty β] {F : Fam α} {d : ℕ}
    (uc : UC F) (top : univ ∈ F) (hd : ∀ x, degree F x ≤ d)
    (size : 2 * Fintype.card α ≤ Fintype.card β) :
    ∃ G : Fam β, Separated G ∧ G.card = F.card + Fintype.card β ∧
      UC G ∧ univ ∈ G ∧ ∀ y, degree G y ≤ d + Fintype.card β - 1 := by
  obtain ⟨π, fib⟩ := copy_map size
  obtain ⟨sep, card, huc, ht, deg⟩ := crown_data uc top π fib
  refine ⟨crown π F, sep, card, huc, ht, ?_⟩
  intro y
  rw [deg]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (hd _) _) _

end Slope
