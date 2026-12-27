import Reweight

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

theorem shadow_monotone (hA : Interior A) (hc : Positive c)
    {e : ℝ} (hd : Patient d) (he : Patient e) (hlt : d < e) (j : J) :
    probe A c d j < probe A c e j := by
  let w := (e-d) • A (probe A c d)
  have hw : Positive w := fun k => mul_pos (sub_pos.mpr hlt)
    (acts_positive hA (shadow_positive hA hc hd (probe_resolves hA c hd)) k)
  have h : Resolves A w e (probe A c e - probe A c d) := by
    apply gap_eq.mp
    rw [map_sub,gap_eq.mpr (probe_resolves hA c he)]
    have eq : probe A c d = c + d • A (probe A c d) := probe_resolves hA c hd
    change c - (probe A c d - e • A (probe A c d)) = (e-d) • A (probe A c d)
    rw [sub_smul]
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have h' : probe A c d k = c k + d * A (probe A c d) k := congrFun eq k
    linarith
  exact sub_pos.mp (shadow_positive hA hw he h j)

theorem harvest_lt (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) {i l : I} (hlt : δ i < δ l) (j : J) : X l j < X i j := by
  have h := shadow_monotone hA hc (hδ i) (hδ l) hlt j
  rw [← observe_probe hA hc hδ hx, ← observe_probe hA hc hδ hx] at h
  unfold observed at h
  have he := (div_lt_div_iff₀ (hx.1.1 i j) (hx.1.1 l j)).mp (lt_of_add_lt_add_left h)
  exact lt_of_mul_lt_mul_left he (mul_pos (hc j) (hx.1.2 j)).le

theorem harvest_order (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (i l : I) (j : J) :
    X l j < X i j ↔ δ i < δ l := by
  refine ⟨?_, fun h => harvest_lt hA hc hδ hx h j⟩
  intro h
  rcases lt_trichotomy (δ i) (δ l) with hl | eq | hg
  · exact hl
  · exact (h.ne ((congrFun ((duplicate_iff hA hc hδ hx i l).mpr eq) j).symm)).elim
  · exact ((harvest_lt hA hc hδ hx hg j).not_ge h.le).elim

omit [Fintype J] [Nonempty J] [Fintype I] in
theorem reciprocal_affine (hδ : Discounts δ) (hη : Discounts η)
    {a b : ℝ} (hl : Linked δ η a b) (i : I) :
    (η i)⁻¹ = a * (δ i)⁻¹ + b := by
  have hd := (hδ i).1.ne'
  have he := (hη i).1.ne'
  field_simp
  linarith [hl i]

theorem scale_positive (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hB : Interior B) (hη : Discounts η) (hx' : Nash B g c η X)
    (hs : 1 < (support δ).card) {a b : ℝ} (hl : Linked δ η a b) : 0 < a := by
  obtain ⟨t,ht,r,hr,hne⟩ := one_lt_card.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨l,_,rfl⟩ := mem_image.mp hr
  have h (s t : I) (hlt : δ s < δ t) : 0 < a := by
    have hh := (harvest_order hB hc hη hx' s t (Classical.arbitrary J)).mp
      (harvest_lt hA hc hδ hx hlt _)
    have h0 := (one_div_lt_one_div_of_lt (hη s).1 hh)
    simp only [one_div,reciprocal_affine hδ hη hl] at h0
    have h1 := one_div_lt_one_div_of_lt (hδ s).1 hlt
    simp only [one_div] at h1
    by_contra! ha
    exact (mul_le_mul_of_nonpos_left h1.le ha).not_gt (lt_of_add_lt_add_right h0)
  exact hne.lt_or_gt.elim (h i l) (h l i)

end Commons
