import Lifts
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Fibre relabelling over the labelled bouquet. -/
def conjugates (σ : Equiv.Perm V) (xs ys : List V) : Prop :=
  List.Forall₂ (fun x y => ∀ u, σ (u + x) = σ u + y) xs ys

def equivalent (xs ys : List V) : Prop := ∃ σ : Equiv.Perm V, conjugates σ xs ys

theorem conjugates_edge {σ : Equiv.Perm V} {xs ys : List V} (h : conjugates σ xs ys)
    {x : V} (hx : x ∈ xs) : ∃ y, ∀ u, σ (u+x) = σ u + y := by
  induction h with
  | nil => simp at hx
  | cons he _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, he⟩
    exact ih hx

theorem translates {σ : Equiv.Perm V} {xs ys : List V} (h : conjugates σ xs ys)
    {w : V} (hw : Walk xs 0 w) (u : V) :
    σ (u + w) - σ 0 = (σ u - σ 0) + (σ w - σ 0) := by
  induction hw with
  | refl => simp
  | step _ hx ih =>
    obtain ⟨y, hy⟩ := conjugates_edge h hx
    rw [← add_assoc, hy, hy, add_sub_right_comm, ih]
    abel

theorem conjugates_map {σ : Equiv.Perm V} {xs ys : List V} (h : conjugates σ xs ys) :
    ys = xs.map (fun x => σ x - σ 0) := by
  induction h with
  | nil => rfl
  | @cons x y _ _ he _ ih =>
    have hxy : σ x = σ 0 + y := by simpa using he 0
    simp [ih, hxy]

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]

def normalized (σ : Equiv.Perm V) {xs ys : List V} (h : conjugates σ xs ys)
    (hc : ∀ u v, Walk xs u v) : V ≃ₗ[ZMod p] V := by
  let f : V →+ V := {
    toFun := fun v => σ v - σ 0
    map_zero' := sub_self _
    map_add' := fun u v => translates h (hc 0 v) u }
  exact {
    toFun := f
    invFun := fun v => σ.symm (v + σ 0)
    left_inv := fun v => by simp [f]
    right_inv := fun v => by simp [f]
    map_add' := f.map_add
    map_smul' := fun a v => by
      change f (a • v) = a • f v
      rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
        map_nsmul] }

theorem fibre_rigidity (xs ys : List V) (hc : ∀ u v, Walk xs u v) :
    equivalent xs ys ↔ ∃ T : V ≃ₗ[ZMod p] V, ys = xs.map T := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨normalized p σ h hc, conjugates_map h⟩
  · rintro ⟨T, rfl⟩
    refine ⟨T.toEquiv, ?_⟩
    clear hc
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (fun u => T.map_add u x) ih

theorem map_determined (xs : List V) (hc : ∀ u v, Walk xs u v)
    (S T : V ≃ₗ[ZMod p] V) (he : xs.map S = xs.map T) : S = T := by
  have he' := List.map_inj_left.mp he
  ext v
  induction hc 0 v with
  | refl => simp
  | step _ hx ih => rw [map_add, map_add, ih, he' _ hx]

end Ramification
