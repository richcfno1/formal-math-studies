import Exchange

/-! Lattice structure of all ties and monotonicity with respect to roughness. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

theorem rank_mix (hx : Optimal D h A z x) (hy : Optimal D h A z y) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) {w : Fin d → ℝ} (hw : StrictMono w)
    (hm : ∀ i, w i = x i ∨ w i = y i) : Optimal D h A z w := by
  have hg : Design D w := by
    refine ⟨hw,fun i => ?_⟩
    rcases hm i with he | he
    · rw [he]
      exact hx.1.2 i
    · rw [he]
      exact hy.1.2 i
  have he : radius h A w z - radius h A x z = 0 := by
    rw [gap h A hx.1 hg hz]
    refine sum_eq_zero fun i _ => ?_
    rcases hm i with hi | hi
    · rw [hi,slack_self h A hx.1.1,zero_mul]
    · rw [hi,slack,unique_contact hx hz hh hA hy hz,contact_node h A hy.1.1,← mul_assoc,
        signs_sq,one_mul,sub_self,zero_mul]
  exact ⟨hg,fun v hv => (sub_eq_zero.mp he).le.trans (hx.2 _ hv)⟩

theorem tie_lattice (hx : Optimal D h A z x) (hy : Optimal D h A z y) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A) :
    Optimal D h A z (fun i => min (x i) (y i)) ∧
    Optimal D h A z (fun i => max (x i) (y i)) := by
  constructor
  · exact rank_mix hx hy hz hh ha (fun _ _ hi => min_lt_min (hx.1.1 hi) (hy.1.1 hi))
      (fun _ => min_choice _ _)
  · exact rank_mix hx hy hz hh ha (fun _ _ hi => max_lt_max (hx.1.1 hi) (hy.1.1 hi))
      (fun _ => max_choice _ _)

theorem slope_drop (hx : Optimal D h A z x) (hy : Optimal D h B z y) (hab : A < B) :
    factor y z ≤ factor x z := by
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  unfold radius at h₁ h₂
  by_contra! hn
  linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hn)]

theorem through_tie (hx : Optimal D h A z x) (hy : Optimal D h B z y) (hab : A < B)
    (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 ≤ h a)
    {c : ℝ} (hc : 0 ≤ c) (hxc : Optimal D h c z x) (hyc : Optimal D h c z y) :
    ∀ i, x i ≤ y i := by
  obtain ⟨hm,hM⟩ := tie_lattice hxc hyc hz hh hc
  intro i
  by_contra! hn
  rcases lt_or_ge A c with h | h
  · apply (slope_drop hx hm h).not_gt
    exact prod_lt_prod₀ (fun j _ => sub_pos.mpr (overlap hx.1 hz j))
      (fun j _ => sub_le_sub_left (min_le_left _ _) z)
      ⟨i,mem_univ _,sub_lt_sub_left (min_lt_of_right_lt hn) z⟩
  · apply (slope_drop hM hy (h.trans_lt hab)).not_gt
    exact prod_lt_prod₀ (fun j _ => sub_pos.mpr (overlap hM.1 hz j))
      (fun j _ => sub_le_sub_left (le_max_right _ _) z)
      ⟨i,mem_univ _,sub_lt_sub_left (lt_max_of_lt_left hn) z⟩

def betweenSlopes (D : Finset ℝ) (z : ℝ) (x y : Fin d → ℝ) :=
  (menu D d).filter fun w => factor y z < factor w z ∧ factor w z < factor x z

theorem split_slopes {w : Fin d → ℝ} (hw : w ∈ betweenSlopes D z x y) :
    betweenSlopes D z x w ⊂ betweenSlopes D z x y ∧
    betweenSlopes D z w y ⊂ betweenSlopes D z x y := by
  obtain ⟨hy,hx⟩ := (mem_filter.mp hw).2
  constructor
  · apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨w,hw,fun h => lt_irrefl _ (mem_filter.mp h).2.1⟩
    intro v hv
    obtain ⟨h,hw',hx'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,hy.trans hw',hx'⟩
  · apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨w,hw,fun h => lt_irrefl _ (mem_filter.mp h).2.2⟩
    intro v hv
    obtain ⟨h,hy',hw'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,hy',hw'.trans hx⟩

theorem strict_drop (hx : Optimal D h A z x) (hy : Optimal D h B z y) (hab : A ≤ B)
    (hs : radius h A x z < radius h A y z ∨ radius h B y z < radius h B x z) :
    factor y z < factor x z := by
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  unfold radius at h₁ h₂ hs
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hn)
  rcases hs with h | h <;> linarith

theorem design_path (hx : Optimal D h A z x) (hy : Optimal D h B z y)
    (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A) (hab : A < B) :
    ∀ i, x i ≤ y i := by
  generalize he : betweenSlopes D z x y = s
  induction s using Finset.strongInductionOn generalizing x y A B with
  | _ s ih =>
    let f := fun c => radius h c x z - radius h c y z
    have hf : Continuous f := by
      unfold f radius
      fun_prop
    obtain ⟨c,⟨hc₁,hc₂⟩,hc⟩ := intermediate_value_Icc hab.le hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f A) (f B) from
        ⟨sub_nonpos.mpr (hx.2 _ hy.1),sub_nonneg.mpr (hy.2 _ hx.1)⟩)
    have hxy : radius h c x z = radius h c y z := sub_eq_zero.mp hc
    have hd : d ≤ D.card := by
      have h₀ : univ.image x ⊆ D := image_subset_iff.mpr fun i _ => hx.1.2 i
      simpa [card_image_of_injective _ hx.1.1.injective] using card_le_card h₀
    obtain ⟨w,hw⟩ := best h c z hd
    rcases (hw.2 _ hx.1).eq_or_lt with heq | hlt
    · exact through_tie hx hy hab hz hh (ha.trans hc₁)
        ⟨hx.1,fun v hv => heq.ge.trans (hw.2 _ hv)⟩
        ⟨hy.1,fun v hv => (heq.trans hxy).ge.trans (hw.2 _ hv)⟩
    have h₁ : A < c := hc₁.lt_of_ne (fun h => by
      subst c
      exact hlt.not_ge (hx.2 _ hw.1))
    have h₂ : c < B := hc₂.lt_of_ne (fun h => by
      subst c
      exact hlt.not_ge (hxy.le.trans (hy.2 _ hw.1)))
    have hm : w ∈ betweenSlopes D z x y := mem_filter.mpr ⟨mem_menu.mpr hw.1,
      strict_drop hw hy hc₂ (.inl (hlt.trans_eq hxy)),strict_drop hx hw hc₁ (.inr hlt)⟩
    obtain ⟨hxw,hwy⟩ := split_slopes hm
    subst s
    intro i
    exact (ih _ hxw hx hw ha h₁ rfl i).trans (ih _ hwy hw hy (ha.trans hc₁) h₂ rfl i)

end Exterior
