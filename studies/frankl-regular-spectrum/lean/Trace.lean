import Families

/-! Traces on a smaller ground set, including arbitrary relabellings. -/

open Finset

namespace Spectrum

variable {u : Bool} {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

def trace (e : γ → β) (G : Finset (Finset β)) : Finset (Finset γ) :=
  G.image (liftRow e)

theorem trace_pad {F : Finset (Finset α)} {r : ℕ} (h : Profile u F r)
    (π : β → α) {e : γ → β} (he : Function.Injective e) :
    trace e (pad π F) = pad (π ∘ e) F := by
  have comp (A : Finset α) : liftRow e (liftRow π A) = liftRow (π ∘ e) A := by
    ext
    simp
  have erase (x : γ) : liftRow e (univ.erase (e x)) = univ.erase x := by
    ext
    simp [he.eq_iff]
  ext S
  constructor
  · intro hs
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
    rcases mem_union.mp hT with hT|hT
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp hT
      exact mem_union_left _ (mem_image.mpr ⟨A,hA,(comp A).symm⟩)
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hT
      by_cases hx : ∃ y, e y = x
      · obtain ⟨y,rfl⟩ := hx
        rw [erase]
        exact pad_cofull _ _
      · refine mem_union_left _ (mem_image.mpr ⟨univ,h.top,?_⟩)
        ext y
        simp [show e y ≠ x from fun hy => hx ⟨y,hy⟩]
  · intro hs
    rcases mem_union.mp hs with hs|hs
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ hA),comp A⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨_,pad_cofull π (e x),erase x⟩

/-- At least k + 2 copies guarantee two survivors after k deletions. -/
def Thick (π : β → α) (k : ℕ) : Prop :=
  ∀ x, ∃ f : Fin (k + 2) → β, Function.Injective f ∧ ∀ i, π (f i) = x

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
theorem Thick.survivors {π : β → α} {k : ℕ} (h : Thick π k)
    {e : γ → β} (he : Function.Injective e) (hk : Fintype.card β ≤ Fintype.card γ + k)
    (x : α) (y : β) : ∃ z, e z ≠ y ∧ π (e z) = x := by
  obtain ⟨f,hf,hx⟩ := h x
  by_contra hc
  have hd : Disjoint (univ.image e) ((univ.image f).erase y) := by
    rw [disjoint_left]
    intro b hb hb'
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    obtain ⟨hne,hm⟩ := mem_erase.mp hb'
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    exact hc ⟨z,hne,hi ▸ hx i⟩
  have hle := card_le_univ ((univ.image e) ∪ (univ.image f).erase y)
  rw [card_union_of_disjoint hd,card_image_of_injective _ he,card_univ] at hle
  have hcard : (univ.image f).card = k + 2 := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  by_cases hm : y ∈ univ.image f
  · rw [card_erase_of_mem hm] at hle
    omega
  · rw [erase_eq_of_notMem hm] at hle
    omega

/-- Arbitrary restrictions losing at most k points have exactly the predicted
size after merging repeated rows. They retain every surviving omission count. -/
structure Stable (u : Bool) (G : Finset (Finset β)) (r k : ℕ) : Prop where
  room : k < Fintype.card β
  reg : Profile u G r
  all : Cofull G
  restrict : ∀ {δ : Type} [Fintype δ] [DecidableEq δ] (e : δ → β),
    Function.Injective e → Fintype.card β ≤ Fintype.card δ + k →
    Profile u (trace e G) r ∧ Cofull (trace e G) ∧
      (trace e G).card + Fintype.card β = G.card + Fintype.card δ ∧
      ∀ y, ((trace e G).filter (fun S => y ∉ S)).card =
        (G.filter (fun S => e y ∉ S)).card

theorem stable_pad {F : Finset (Finset α)} {r k : ℕ} (h : Profile u F r)
    {π : β → α} (ht : Thick π k) (hr : k < Fintype.card β) :
    Stable u (pad π F) (r + 1) k ∧ (pad π F).card = F.card + Fintype.card β := by
  have hsurj : Function.Surjective π := by
    intro x
    obtain ⟨f,_,hf⟩ := ht x
    exact ⟨_,hf 0⟩
  have htwin : ∀ y, ∃ z, z ≠ y ∧ π z = π y := by
    intro y
    exact ht.survivors (e := id) Function.injective_id (Nat.le_add_right _ _) (π y) y
  have hcard := pad_card (F := F) hsurj htwin
  refine ⟨⟨hr,h.pad hsurj htwin,pad_cofull π,?_⟩,hcard⟩
  intro δ _ _ e he hk
  have hs : Function.Surjective (π ∘ e) := by
    intro x
    obtain ⟨y,_⟩ := hsurj x
    obtain ⟨z,_,hz⟩ := ht.survivors he hk x y
    exact ⟨z,hz⟩
  have hh : ∀ y, ∃ z, z ≠ y ∧ (π ∘ e) z = (π ∘ e) y := by
    intro y
    obtain ⟨z,hn,hz⟩ := ht.survivors he hk (π (e y)) (e y)
    exact ⟨z,fun hzy => hn (congrArg e hzy),hz⟩
  rw [trace_pad h π he, pad_card hs hh, hcard]
  refine ⟨h.pad hs hh,pad_cofull _,by omega,?_⟩
  intro y
  rw [pad_omissions hs hh,pad_omissions hsurj htwin]
  rfl

end Spectrum
