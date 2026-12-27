import UTParent

/-! # Reconstruction from pair counts and support of shared triples -/

namespace TreeD
open Finset
noncomputable section
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (G : Space X) (H : Space Y)

def Isometric := ∃ e : X ≃ Y, ∀ x y, H.d (e x) (e y) = G.d x y

theorem distance_bound (f : X → Y)
    (hf : ∀ i, 0 < i → ∀ x ∈ clade G i, f x ∈ clade H i) (x y : X) :
    H.d (f x) (f y) ≤ G.d x y := by
  by_cases h : x = y
  · rw [h,(H.sep _ _).mpr rfl]
    exact Nat.zero_le _
  have hi := Nat.pos_of_ne_zero (mt (G.sep _ _).mp h)
  exact close H hi (hf _ hi x ((in_clade G).mpr ⟨y,rfl⟩))
    (hf _ hi y ((in_clade G).mpr ⟨x,G.sym _ _⟩))

theorem iso_joint (h : Isometric G H) (i j : ℕ) : joint G i j = joint H i j := by
  obtain ⟨e,h⟩ := h
  have he (x : X) (k : ℕ) : (sphere G x k).card = (sphere H (e x) k).card := by
    apply card_equiv e
    intro z
    simp [sphere,h]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [he x,he x j])

theorem joint_observed (h : ∀ i j, joint G i j = joint H i j) : Observed G H := by
  constructor
  · intro i
    rw [← zero_column,← zero_column,h]
  · intro i j _ _
    rw [← shared,← shared,h]

variable [Nontrivial X] [Nontrivial Y]

theorem reconstruct (h : Observed G H) : Isometric G H := by
  have hc (i : ℕ) : Fintype.card {x // parent G x = i} = Fintype.card {x // parent H x = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact attachment_eq G H h i
  let a (i : ℕ) := Fintype.equivOfCardEq (hc i)
  let e := Equiv.ofFiberEquiv (f := parent G) (g := parent H) a
  have hE (i : ℕ) (hi : 0 < i) (x : X) : e x ∈ clade H i ↔ x ∈ clade G i := by
    have hmap : parent H (e x) = parent G x := Equiv.ofFiberEquiv_map a x
    rw [path G hi,path H hi,hmap,below_eq G H h]
  refine ⟨e,fun x y => le_antisymm ?_ ?_⟩
  · exact distance_bound G H e (fun i hi z => (hE i hi z).mpr) x y
  have hh : ∀ i, 0 < i → ∀ y ∈ clade H i, e.symm y ∈ clade G i := by
    intro i hi y hy
    exact (hE i hi _).mp (by rw [Equiv.apply_symm_apply];exact hy)
  simpa using distance_bound H G e.symm hh (e x) (e y)

theorem iff_joint : Isometric G H ↔ ∀ i j, joint G i j = joint H i j :=
  ⟨iso_joint G H,fun h => reconstruct G H (joint_observed G H h)⟩

theorem iff_observed : Isometric G H ↔ Observed G H :=
  ⟨fun h => joint_observed G H (iso_joint G H h),reconstruct G H⟩

end
end TreeD
