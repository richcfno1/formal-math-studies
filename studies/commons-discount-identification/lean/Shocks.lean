import Measurements

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

variable {V : Type} [AddCommGroup V] [Module ℝ V] {F : Tech J →ₗ[ℝ] V}

theorem measured_one (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) (i : I) :
    Calibrated A g c X δ {i} F ↔ F (dropAlong c f) ≠ δ i • F A := by
  rw [detects_iff hA hc hδ hx, image_singleton]
  constructor
  · intro hh h
    have hp : Parallel A c (support δ) (pencil A c f (-(δ i)) 1) :=
      (plane_iff hA hc hy (support_valid hδ) hs hf).mpr ⟨_,_,rfl⟩
    have hz : Fixed A c {δ i} (pencil A c f (-(δ i)) 1) := by
      intro t ht
      rw [mem_singleton.mp ht,pencil_probe hA (hδ i) hf,one_mul,neg_add_cancel,zero_smul]
    have he := hh _ hp hz (by simp [pencil,h])
    have h0 := pencil_zero hA hc (support_valid hδ)
      (lt_of_le_of_lt (show 1 ≤ Fintype.card J from Fintype.card_pos) hs) hf he
    exact one_ne_zero h0.2
  · intro h D hp hz hF
    obtain ⟨a,b,rfl⟩ := (plane_iff hA hc hy (support_valid hδ) hs hf).mp hp
    have he := hz (δ i) (mem_singleton_self _)
    rw [pencil_probe hA (hδ i) hf] at he
    have ea := eq_neg_of_add_eq_zero_left
      ((smul_eq_zero.mp he).resolve_right (probe_ne hA hc (hδ i)))
    simp only [pencil,map_add,map_smul,ea,neg_smul,mul_smul] at hF
    have h0 : b • (F (dropAlong c f) - δ i • F A) = 0 := by
      rw [smul_sub,sub_eq_neg_add]
      exact hF
    have hb := (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr h)
    simp [pencil,ea,hb]

/-- For output weights z, the response to an arbitrary log-survival shock w
    is obtained by pairing this vector against w. -/
def sensor (z : J → ℝ) : Tech J →ₗ[ℝ] (J → ℝ) :=
  { toFun := fun A => A z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [Nonempty J] in
theorem sensor_response (A : Tech J) (z w : J → ℝ) :
    pair z (forward A w) = pair (sensor z A) w := transpose_pair A z w

theorem blind_line (hA : Interior A) (hd : Patient d)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) (z : J → ℝ) :
    dropAlong c f z = d • A z ↔ ∃ a : ℝ, z = a • probe A c d := by
  constructor
  · intro h
    refine ⟨f z,gap_injective hA hd ?_⟩
    have e : gapMap A d z = f z • c := by
      change z - d • A z = _
      rw [← h,drop_apply,sub_sub_cancel]
    rw [e,map_smul,gap_eq.mpr (probe_resolves hA c hd)]
  · rintro ⟨a,rfl⟩
    rw [map_smul,map_smul,drop_probe hA hd hf,smul_comm]

theorem sensor_iff (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    (hi : ¬ Function.Injective A) (i : I) (z : J → ℝ) :
    Calibrated A g c X δ {i} (sensor z) ↔
      ¬ ∃ a : ℝ, z = a • observed X c i := by
  obtain ⟨f,hf⟩ := normalized_exists hy hi
  rw [measured_one hA hc hδ hx hy hs hf,observe_probe hA hc hδ hx]
  exact not_congr (blind_line hA (hδ i) hf z)


theorem single_output [Nontrivial J] (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    (hi : ¬ Function.Injective A) (i : I) (k : J) :
    Calibrated A g c X δ {i} (sensor (Pi.single k 1)) := by
  apply (sensor_iff hA hc hδ hx hy hs hi i _).mpr
  rintro ⟨a,ha⟩
  obtain ⟨j,hj⟩ := exists_ne k
  have e := congrFun ha j
  simp [hj] at e
  have hp := shadow_positive hA hc (hδ i) (((nash_observed hA hc hδ).mp hx).2 i)
  have hz : a = 0 := by
    exact e.resolve_right (hp j).ne'
  have eq := congrFun ha k
  simp [hz] at eq

end Commons
