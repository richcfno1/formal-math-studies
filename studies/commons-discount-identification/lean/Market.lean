import Perturb

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

def support (δ : I → ℝ) := univ.image δ

def Matches (g c : J → ℝ) (X : I → J → ℝ) (δ : I → ℝ) (L : Finset I)
    (B : Tech J) (η : I → ℝ) : Prop :=
  Interior B ∧ Discounts η ∧ (∀ i ∈ L, η i = δ i) ∧ Nash B g c η X

def Identified (A : Tech J) (g c : J → ℝ) (X : I → J → ℝ)
    (δ : I → ℝ) (L : Finset I) : Prop :=
  ∀ B η, Matches g c X δ L B η → B = A ∧ η = δ

omit [Fintype J] [Nonempty J] in
theorem support_mem (δ : I → ℝ) (i : I) : δ i ∈ support δ :=
  mem_image_of_mem δ (mem_univ i)

omit [Fintype J] [Nonempty J] in
theorem support_valid (hδ : Discounts δ) : Valid (support δ) := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact hδ i

omit [Fintype J] [Nonempty J] in
theorem anchor_subset (L : Finset I) (δ : I → ℝ) : L.image δ ⊆ support δ :=
  image_subset_image (subset_univ _)

theorem observe_probe (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (i : I) : observed X c i = probe A c (δ i) :=
  shadow_unique hA (hδ i) (((nash_observed hA hc hδ).mp hx).2 i)
    (probe_resolves hA c (hδ i))

theorem duplicate_iff (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (i j : I) : X i = X j ↔ δ i = δ j := by
  constructor
  · intro h
    have he : observed X c j = observed X c i := by ext k; simp [observed,h]
    have hQ := ((nash_observed hA hc hδ).mp hx).2
    have hi : observed X c i = c + δ i • A (observed X c i) := hQ i
    have hj : observed X c j = c + δ j • A (observed X c j) := hQ j
    rw [he] at hj
    have eq := add_left_cancel (hi.symm.trans hj)
    rw [observe_probe hA hc hδ hx] at eq
    exact (smul_left_inj (probe_ne hA hc (hδ i))).mp eq
  · intro h
    have hQ := ((nash_observed hA hc hδ).mp hx).2
    have e : observed X c i = observed X c j := by
      rw [observe_probe hA hc hδ hx,observe_probe hA hc hδ hx,h]
    have hX := policy_unique hA hc hδ hQ hx
    exact (congrFun hX i).trans ((show policy c (observed X c) i =
      policy c (observed X c) j by ext k; simp [policy,odds,e]).trans (congrFun hX j).symm)

theorem common_probe (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hm : Matches g c X δ L B η) (i : I) :
    B (probe A c (δ i)) = (δ i / η i) • A (probe A c (δ i)) := by
  have hi := ((nash_observed hm.1 hc hm.2.1).mp hm.2.2.2).2 i
  rw [observe_probe hA hc hδ hx] at hi
  have e := add_left_cancel ((show probe A c (δ i) = c + η i • B (probe A c (δ i))
    from hi).symm.trans (probe_resolves hA c (hδ i)))
  rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ (hm.2.1 i).1.ne']

theorem matches_parallel (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hm : Matches g c X δ L B η) :
    Parallel A c (support δ) B := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact ⟨_,common_probe hA hc hδ hx hm i⟩

theorem matched_direction (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hm : Matches g c X δ L B η) :
    Parallel A c (support δ) (B-A) ∧ Fixed A c (L.image δ) (B-A) := by
  have he := common_probe hA hc hδ hx hm
  have hp : Parallel A c (support δ) (B-A) := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨δ i / η i - 1, by rw [LinearMap.sub_apply,he,sub_smul,one_smul]⟩
  have hz : Fixed A c (L.image δ) (B-A) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    rw [LinearMap.sub_apply,he,hm.2.2.1 i hi,div_self (hδ i).1.ne',one_smul,sub_self]
  exact ⟨hp,hz⟩

theorem same_technology (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hm : Matches g c X δ L B η) (hba : B = A) :
    η = δ := by
  have he := common_probe hA hc hδ hx hm
  ext i
  have hi := he i
  rw [hba] at hi
  apply Eq.symm
  apply (div_eq_one_iff_eq (hm.2.1 i).1.ne').mp
  exact (smul_left_inj (probe_ne hA hc (hδ i))).mp (hi.symm.trans (one_smul ℝ _).symm)

theorem rigid_identifies (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hr : Rigid A c (support δ) (L.image δ)) :
    Identified A g c X δ L := by
  intro B η hm
  obtain ⟨hp,hz⟩ := matched_direction hA hc hδ hx hm
  have he := sub_eq_zero.mp (hr _ hp hz)
  exact ⟨he,same_technology hA hc hδ hx hm he⟩

end Commons
