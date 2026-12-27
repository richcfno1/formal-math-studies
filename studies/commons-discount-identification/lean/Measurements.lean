import Families

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

variable {V : Type} [AddCommGroup V] [Module ℝ V] {F : Tech J →ₗ[ℝ] V}

def Calibrated (A : Tech J) (g c : J → ℝ) (X : I → J → ℝ)
    (δ : I → ℝ) (L : Finset I) (F : Tech J →ₗ[ℝ] V) : Prop :=
  ∀ B η, Matches g c X δ L B η → F B = F A → B = A ∧ η = δ

def Detects (A : Tech J) (c : J → ℝ) (S K : Finset ℝ) (F : Tech J →ₗ[ℝ] V) : Prop :=
  ∀ D, Parallel A c S D → Fixed A c K D → F D = 0 → D = 0

theorem measured_ambiguity (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hp : Parallel A c (support δ) D)
    (hz : Fixed A c (L.image δ) D) (hF : F D = 0) :
    ∃ a : ℝ → ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      Matches g c X δ L (A+t • D) (drift δ a t) ∧ F (A+t • D) = F A := by
  obtain ⟨a,ha⟩ := open_matches hA hc hδ hx hp hz
  exact ⟨a,ha.mono fun _ hm => ⟨hm,by simp [hF]⟩⟩

theorem detects_iff (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) :
    Calibrated A g c X δ L F ↔ Detects A c (support δ) (L.image δ) F := by
  constructor
  · intro hh D hp hz hF
    obtain ⟨a,ha⟩ := measured_ambiguity hA hc hδ hx hp hz hF
    obtain ⟨t,ht,hm,hf⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (ha.filter_mono nhdsWithin_le_nhds)).exists
    have he := (hh _ _ hm hf).1
    exact (smul_eq_zero.mp (add_eq_left.mp he)).resolve_left (show 0 < t from ht).ne'
  · intro hh B η hm hF
    obtain ⟨hp,hz⟩ := matched_direction hA hc hδ hx hm
    have he := sub_eq_zero.mp (hh _ hp hz (by simp [hF]))
    exact ⟨he,same_technology hA hc hδ hx hm he⟩

theorem measured_line (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    (hi : Function.Injective A) :
    Calibrated A g c X δ ∅ F ↔ F A ≠ 0 := by
  rw [detects_iff hA hc hδ hx]
  constructor
  · intro hh hF
    apply tech_ne hA hc
    exact hh A (fun t _ => ⟨1,by simp⟩) (by simp [Fixed]) hF
  · intro hF D hp _ h
    obtain ⟨a,rfl⟩ := (line_iff hA hc hy (support_valid hδ) hs hi).mp hp
    rw [map_smul,smul_eq_zero] at h
    rw [h.resolve_right hF,zero_smul]

theorem pencil_zero (hA : Interior A) (hc : Positive c) (hv : Valid S)
    (hs : 1 < S.card) {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f)
    {a b : ℝ} (he : pencil A c f a b = 0) : a = 0 ∧ b = 0 := by
  have h (t : ℝ) (ht : t ∈ S) : a+b*t = 0 := by
    have e := pencil_probe hA (hv t ht) hf a b
    rw [he,LinearMap.zero_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_right (probe_ne hA hc (hv t ht))
  obtain ⟨t,ht,r,hr,hne⟩ := one_lt_card.mp hs
  have hb : b = 0 := (mul_eq_zero.mp (show b * (t-r) = 0 by
    linarith [h t ht, h r hr])).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hb] using h t ht,hb⟩

theorem measured_plane (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) :
    Calibrated A g c X δ ∅ F ↔
      ∀ a b : ℝ, a • F A + b • F (dropAlong c f) = 0 → a = 0 ∧ b = 0 := by
  rw [detects_iff hA hc hδ hx]
  constructor
  · intro hh a b he
    have h := (plane_iff hA hc hy (support_valid hδ) hs hf).mpr ⟨a,b,rfl⟩
    apply pencil_zero hA hc (support_valid hδ)
      (lt_of_le_of_lt (show 1 ≤ Fintype.card J from Fintype.card_pos) hs) hf
    exact hh _ h (by simp [Fixed]) (by simp only [pencil, map_add, map_smul]; exact he)
  · intro h D hp _ hF
    obtain ⟨a,b,rfl⟩ := (plane_iff hA hc hy (support_valid hδ) hs hf).mp hp
    simp only [pencil,map_add,map_smul] at hF
    obtain ⟨rfl,rfl⟩ := h a b hF
    simp [pencil]

end Commons
