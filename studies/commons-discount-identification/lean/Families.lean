import Observable

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

/-- Formula with no divisions, also useful when checking calibrations. -/
def Linked (δ η : I → ℝ) (a b : ℝ) : Prop :=
  ∀ i, δ i = η i * (a + b * δ i)

theorem factor_test (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hB : Interior B) (hη : Discounts η) {a b : ℝ}
    (he : ∀ i, B (probe A c (δ i)) = (a + b*δ i) • A (probe A c (δ i))) :
    Nash B g c η X ↔ Linked δ η a b := by
  rw [nash_observed hB hc hη, and_iff_right hx.1]
  apply forall_congr'
  intro i
  rw [observe_probe hA hc hδ hx]
  have h : probe A c (δ i) = c + δ i • A (probe A c (δ i)) := probe_resolves hA c (hδ i)
  unfold Resolves
  rw [he i, ← mul_smul]
  constructor
  · exact fun g => (smul_left_inj (probe_ne hA hc (hδ i))).mp (add_left_cancel (h.symm.trans g))
  · intro g
    rw [← g]
    exact h

omit [Fintype J] [Nonempty J] [Fintype I] in
theorem linked_scale (hδ : Discounts δ) (hη : Discounts η)
    {a b : ℝ} (he : Linked δ η a b) (i : I) :
    δ i < a + b*δ i ∧ η i = δ i / (a + b*δ i) := by
  have h : 0 < η i * (a + b*δ i) := by rw [← he i]; exact (hδ i).1
  have hpos := pos_of_mul_pos_right h (hη i).1.le
  exact ⟨(he i).trans_lt (by simpa using mul_lt_mul_of_pos_right (hη i).2 hpos),
    (eq_div_iff hpos.ne').mpr (he i).symm⟩

theorem nonsingular_family (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hB : Interior B) (hη : Discounts η)
    (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card) (hi : Function.Injective A) :
    Nash B g c η X ↔ ∃ a, B = a • A ∧ Linked δ η a 0 := by
  have he (a : ℝ) (e : B = a • A) : Nash B g c η X ↔ Linked δ η a 0 :=
    factor_test hA hc hδ hx hB hη (fun i => by simp [e])
  constructor
  · intro h
    have hm : Matches g c X δ ∅ B η := ⟨hB,hη,by simp,h⟩
    obtain ⟨a,ha⟩ := (line_iff hA hc hy (support_valid hδ) hs hi).mp
      (matches_parallel hA hc hδ hx hm)
    exact ⟨a,ha,(he a ha).mp h⟩
  · rintro ⟨a,e,h⟩
    exact (he a e).mpr h

theorem singular_family (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hB : Interior B) (hη : Discounts η)
    (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) :
    Nash B g c η X ↔ ∃ a b, B = pencil A c f a b ∧ Linked δ η a b := by
  have he (a b : ℝ) (e : B = pencil A c f a b) : Nash B g c η X ↔ Linked δ η a b :=
    factor_test hA hc hδ hx hB hη (fun i => by rw [e,pencil_probe hA (hδ i) hf])
  constructor
  · intro h
    have hm : Matches g c X δ ∅ B η := ⟨hB,hη,by simp,h⟩
    obtain ⟨a,b,e⟩ := (plane_iff hA hc hy (support_valid hδ) hs hf).mp
      (matches_parallel hA hc hδ hx hm)
    exact ⟨a,b,e,(he a b e).mp h⟩
  · rintro ⟨a,b,e,h⟩
    exact (he a b e).mpr h

end Commons
