import Market

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

def drift (δ : I → ℝ) (a : ℝ → ℝ) (t : ℝ) := fun i => δ i / (1 + t * a (δ i))

/-- A genuine interval of admissible models realizes each kernel direction. -/
theorem open_matches (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hp : Parallel A c (support δ) D)
    (hz : Fixed A c (L.image δ) D) :
    ∃ a : ℝ → ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      Matches g c X δ L (A+t • D) (drift δ a t) := by
  obtain ⟨a,ha,hz'⟩ := gains_exist hA hc (support_valid hδ) (anchor_subset L δ) hp hz
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, δ i < 1 + t * a (δ i) :=
    eventually_all.mpr fun i => small_affine (hδ i).2 _
  refine ⟨a, ?_⟩
  filter_upwards [h,perturb_interior hA D] with t ht he
  have hη : Discounts (drift δ a t) := fun i => perturb_discount (hδ i) (ht i)
  refine ⟨he,hη,?_,(nash_observed he hc hη).mpr ⟨hx.1,?_⟩⟩
  · intro i hi
    simp [drift,hz' _ (mem_image_of_mem δ hi)]
  · intro i
    rw [observe_probe hA hc hδ hx]
    exact perturb_formula hA (hδ i) (ha _ (support_mem δ i)) (ht i)

theorem identified_iff_rigid (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) :
    Identified A g c X δ L ↔ Rigid A c (support δ) (L.image δ) := by
  refine ⟨?_, rigid_identifies hA hc hδ hx⟩
  intro hi D hp hz
  obtain ⟨a,ha⟩ := open_matches hA hc hδ hx hp hz
  obtain ⟨t,ht,hm⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists
  have e := (hi _ _ hm).1
  exact (smul_eq_zero.mp (add_eq_left.mp e)).resolve_left (show 0 < t from ht).ne'

theorem identification (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) :
    Identified A g c X δ L ↔ Cyclic A c ∧ Enough A (support δ) (L.image δ) :=
  (identified_iff_rigid hA hc hδ hx).trans
    (rigid_iff hA hc (support_valid hδ) (anchor_subset L δ))

theorem ambiguity_interval (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hi : ¬ Identified A g c X δ L) :
    ∃ (D : Tech J) (a : ℝ → ℝ),
      Function.Injective (fun t : ℝ => A+t • D) ∧
      ∀ᶠ t : ℝ in 𝓝 0, Matches g c X δ L (A+t • D) (drift δ a t) := by
  have h := mt (identified_iff_rigid hA hc hδ hx).mpr hi
  unfold Rigid at h
  push Not at h
  obtain ⟨D,hp,hz,hn⟩ := h
  obtain ⟨a,ha⟩ := open_matches hA hc hδ hx hp hz
  exact ⟨D,a,fun _ _ e => (smul_left_inj hn).mp (add_left_cancel e),ha⟩

theorem anchors_square (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hs : (support δ).card = Fintype.card J) :
    Identified A g c X δ L ↔ Cyclic A c ∧ L.image δ = support δ :=
  (identified_iff_rigid hA hc hδ hx).trans
    (square_threshold hA hc (support_valid hδ) (anchor_subset L δ) hs)

theorem anchors_singular (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hs : Fintype.card J < (support δ).card)
    (hi : ¬ Function.Injective A) :
    Identified A g c X δ L ↔ Cyclic A c ∧ 1 < (L.image δ).card :=
  (identified_iff_rigid hA hc hδ hx).trans
    (singular_many hA hc (support_valid hδ) (anchor_subset L δ) hs hi)

theorem anchors_invertible (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hs : Fintype.card J < (support δ).card)
    (hi : Function.Injective A) :
    Identified A g c X δ L ↔ Cyclic A c ∧ (L.image δ).Nonempty :=
  (identified_iff_rigid hA hc hδ hx).trans
    (nonsingular_many hA hc (support_valid hδ) (anchor_subset L δ) hs hi)

end Commons
