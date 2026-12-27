import Rigidity

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

def Normalized (A : Tech J) (c : J → ℝ) (f : (J → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  f c = 1 ∧ ∀ x, f (A x) = 0

omit [Nonempty J] in
theorem normalized_exists (hy : Cyclic A c) (hs : ¬ Function.Injective A) :
    ∃ f, Normalized A c f := by
  have h : c ∉ LinearMap.range A := by
    intro hm
    have ht := hy _ hm (fun x _ => ⟨x,rfl⟩)
    exact hs (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp ht))
  obtain ⟨f,hf,hz⟩ := separate h
  exact ⟨f,hf,fun x => hz _ ⟨x,rfl⟩⟩

theorem drop_probe (hA : Interior A) (hd : Patient d)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) :
    dropAlong c f (probe A c d) = d • A (probe A c d) := by
  have h : probe A c d = c + d • A (probe A c d) := probe_resolves hA c hd
  have e := congrArg f h
  rw [map_add, map_smul, hf.1, hf.2, smul_zero, add_zero] at e
  rw [drop_apply, e, one_smul, sub_eq_iff_eq_add']
  exact h

def pencil (A : Tech J) (c : J → ℝ) (f : (J → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :=
  a • A + b • dropAlong c f

theorem pencil_probe (hA : Interior A) (hd : Patient d)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) (a b : ℝ) :
    pencil A c f a b (probe A c d) = (a+b*d) • A (probe A c d) := by
  simp [pencil, drop_probe hA hd hf, add_smul, mul_smul]

theorem line_iff (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : Fintype.card J < S.card) (hi : Function.Injective A) :
    Parallel A c S D ↔ ∃ a : ℝ, D = a • A := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨t,ht⟩ := card_pos.mp (Fintype.card_pos.trans hs)
    obtain ⟨a,ha⟩ := hp t ht
    have hd : Parallel A c S (D - a • A) := by
      intro s h
      obtain ⟨b,hb⟩ := hp s h
      exact ⟨b-a, by simp [hb,sub_smul]⟩
    exact ⟨a, sub_eq_zero.mp (one_zero hA hc hy hv hs hd hi ht (by simp [ha]))⟩
  · rintro ⟨a,rfl⟩ t _
    exact ⟨a,rfl⟩

theorem plane_iff (hA : Interior A) (hc : Positive c) (hy : Cyclic A c)
    (hv : Valid S) (hs : Fintype.card J < S.card)
    {f : (J → ℝ) →ₗ[ℝ] ℝ} (hf : Normalized A c f) :
    Parallel A c S D ↔ ∃ a b, D = pencil A c f a b := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨t,ht,r,hr,hne⟩ := one_lt_card.mp (lt_of_le_of_lt (show 1 ≤ Fintype.card J from Fintype.card_pos) hs)
    obtain ⟨v,hv'⟩ := hp t ht
    obtain ⟨w,hw⟩ := hp r hr
    let b := (v-w)/(t-r)
    let a := v-b*t
    have e : a+b*r = w := by
      have he : b * (t-r) = v-w := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
      unfold a
      linarith
    have hd : Parallel A c S (D - pencil A c f a b) := by
      intro s h
      obtain ⟨u,hu⟩ := hp s h
      exact ⟨u - (a+b*s),by rw [LinearMap.sub_apply, hu, pencil_probe hA (hv s h) hf, sub_smul]⟩
    refine ⟨a,b,sub_eq_zero.mp (two_zeros hA hc hy hv hs hd ht hr hne.symm ?_ ?_)⟩
    · rw [LinearMap.sub_apply, hv', pencil_probe hA (hv t ht) hf, show a + b*t = v from
        sub_add_cancel _ _, sub_self]
    · rw [LinearMap.sub_apply, hw, pencil_probe hA (hv r hr) hf, e, sub_self]
  · rintro ⟨a,b,rfl⟩ t ht
    exact ⟨a+b*t,pencil_probe hA (hv t ht) hf a b⟩

end Commons
