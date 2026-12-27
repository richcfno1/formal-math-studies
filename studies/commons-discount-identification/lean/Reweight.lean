import Shocks

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

variable {w : J → ℝ} {Y : I → J → ℝ}

/-- The same patience must explain a second observed shadow vector. -/
theorem reweighted_factor (hA : Interior A) (hd : Patient d)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) {a b : ℝ}
    {e : ℝ} (he : Patient e) (hl : d = e * (a + b*d))
    (hw : ¬ ∃ r : ℝ, w = r • c)
    (h : Resolves (pencil A c f a b) w e (probe A w d)) : b = 0 := by
  let v := probe A w d
  have eq : v = w + d • A v := probe_resolves hA w hd
  have fE : f v = f w := by
    have e' := congrArg f eq
    rw [map_add,map_smul,hf.2,smul_zero,add_zero] at e'
    exact e'
  have vE : dropAlong c f v = (w - f w • c) + d • A v := by
    rw [drop_apply, fE]
    exact (congrArg (fun u => u - f w • c) eq).trans (add_sub_right_comm _ _ _)
  have act : pencil A c f a b v =
      (a+b*d) • A v + b • (w - f w • c) := by
    rw [pencil,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,vE,
      smul_add,add_smul,mul_smul,add_assoc,add_comm (b • (w - f w • c))]
  have hv : v = w + e • pencil A c f a b v := h
  rw [act,smul_add,← mul_smul,← hl,← add_assoc,← eq] at hv
  have hz := (smul_eq_zero.mp (add_eq_left.mp hv.symm)).resolve_left he.1.ne'
  exact (smul_eq_zero.mp hz).resolve_right (fun h' => hw ⟨_, sub_eq_zero.mp h'⟩)

theorem two_panels_scale (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    (hw : ¬ ∃ r : ℝ, w = r • c) (hB : Interior B) (hη : Discounts η)
    (hx' : Nash B g c η X) (i : I)
    (hw' : Resolves B w (η i) (probe A w (δ i))) :
    ∃ a : ℝ, B = a • A ∧ Linked δ η a 0 := by
  by_cases hi : Function.Injective A
  · exact (nonsingular_family hA hc hδ hx hB hη hy hs hi).mp hx'
  obtain ⟨f,hf⟩ := normalized_exists hy hi
  obtain ⟨a,b,e,hl⟩ := (singular_family hA hc hδ hx hB hη hy hs hf).mp hx'
  rw [e] at hw'
  have hb := reweighted_factor hA (hδ i) hf (hη i) (hl i) hw hw'
  rw [hb] at e hl
  exact ⟨a,by simpa [pencil] using e,hl⟩

/-- With one known discount, the second preference direction eliminates the
    remaining ambiguity even for singular technology. -/
theorem two_panels_identify (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c) (hs : Fintype.card J < (support δ).card)
    (hw : ¬ ∃ r : ℝ, w = r • c) (hp : Positive w) (hY : Nash A g w δ Y)
    (i : I) (hm : Matches g c X δ {i} B η) (hY' : Nash B g w η Y) :
    B = A ∧ η = δ := by
  have h := ((nash_observed hm.1 hp hm.2.1).mp hY').2 i
  rw [observe_probe hA hp hδ hY] at h
  obtain ⟨a,ha,hl⟩ := two_panels_scale hA hc hδ hx hy hs hw hm.1 hm.2.1 hm.2.2.2 i h
  have h0 := hl i
  rw [hm.2.2.1 i (mem_singleton_self _),zero_mul,add_zero] at h0
  have e : a = 1 := mul_left_cancel₀ (hδ i).1.ne' (h0.symm.trans (mul_one _).symm)
  rw [e, one_smul] at ha
  exact ⟨ha,same_technology hA hc hδ hx hm ha⟩

end Commons
