import Rigidity
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
variable (Γ : Subgroup (V ≃ₗ[ZMod p] V)) [Fintype Γ]

def relabel (xs : List V) : Finset (List V) := Finset.univ.image fun g : Γ => xs.map g.val

theorem relabel_size (xs : List V) (hc : ∀ u v, Walk xs u v) :
    (relabel p Γ xs).card = Fintype.card Γ := by
  rw [relabel, Finset.card_image_of_injective, Finset.card_univ]
  exact fun S T h => Subtype.ext (map_determined p xs hc S.val T.val h)

theorem relabel_self (xs : List V) : xs ∈ relabel p Γ xs := by
  apply Finset.mem_image.mpr
  exact ⟨1, Finset.mem_univ _, List.map_id _⟩

theorem relabel_map (xs : List V) (T : Γ) :
    relabel p Γ (xs.map T.val) = relabel p Γ xs := by
  ext ys
  constructor
  · intro hy
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨S * T, Finset.mem_univ _, ?_⟩
    rw [List.map_map]
    rfl
  · intro hy
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨S * T⁻¹, Finset.mem_univ _, ?_⟩
    rw [List.map_map]
    change xs.map ((S * T⁻¹ * T).val) = xs.map S.val
    rw [inv_mul_cancel_right]

theorem relabel_iff (xs ys : List V) :
    relabel p Γ ys = relabel p Γ xs ↔ ys ∈ relabel p Γ xs := by
  constructor
  · intro h
    rw [← h]
    exact relabel_self _ _ _
  · intro h
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h
    exact relabel_map _ _ _ _

theorem unmarked_count (C : Finset (List V))
    (hc : ∀ xs ∈ C, ∀ u v, Walk xs u v)
    (hs : ∀ xs ∈ C, ∀ T : Γ, xs.map T.val ∈ C) :
    C.card = (C.image (relabel p Γ)).card * Fintype.card Γ := by
  have h : Set.MapsTo (relabel p Γ) (↑C) (↑(C.image (relabel p Γ))) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [Finset.card_eq_sum_card_fiberwise h, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro A ha
  obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp ha
  have he : C.filter (fun ys => relabel p Γ ys = relabel p Γ xs) = relabel p Γ xs := by
    ext ys
    rw [Finset.mem_filter, relabel_iff]
    refine and_iff_right_of_imp ?_
    intro hy
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hy
    exact hs xs hx T
  rw [he, relabel_size _ _ xs (hc _ hx)]

end Ramification
