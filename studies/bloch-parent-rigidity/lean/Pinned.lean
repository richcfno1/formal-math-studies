import Rigidity

/-! A missing antipodal pair pins the center and changes the uniqueness test. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

theorem pinned {j : I} (z : r j = 0) {c : Chart E} (g : Good r v c) :
    c.x = v j ∧ c.t = 0 := by
  have a := fits g j
  have b := split_range (g.2.2 j)
  rw [z] at a b
  exact ⟨(sub_eq_zero.mp (norm_le_zero_iff.mp a)).symm,abs_nonpos_iff.mp b⟩

theorem zero_on_surface {d b : E} {R : ℝ} (s : split R 0 d b)
    (e : ‖d‖ = R) : b = 0 := by
  have u := pow_le_pow_left₀ (norm_nonneg _) s.1 2
  have j := pow_le_pow_left₀ (norm_nonneg _) s.2 2
  rw [norm_add_sq_real,e] at u
  rw [norm_sub_sq_real,e] at j
  exact norm_eq_zero.mp (by nlinarith)

theorem pinned_rigidity [Nontrivial E] (one : ∑ i, r i = 1) {j : I} (z : r j = 0) :
    (∃! P, Parent r (contrast v) P) ↔ Fits r v (v j) ∧
      ∀ i k, ‖v i - v j‖ < r i → ‖v k - v j‖ < r k → i = k := by
  rw [parent_unique_iff]
  constructor
  · intro h
    obtain ⟨c,g⟩ := h.exists
    have f := fits g
    rw [(pinned z g).1] at f
    refine ⟨f,?_⟩
    intro i k hi hk
    by_contra ne
    let a := min (r i - ‖v i-v j‖) (r k - ‖v k-v j‖)
    have a0 : 0 < a := lt_min (sub_pos.mpr hi) (sub_pos.mpr hk)
    obtain ⟨y,hy⟩ := exists_ne (0:E)
    let u := (a/‖y‖) • y
    have e : ‖u‖ = a := by
      have d := norm_pos_iff.mpr hy
      rw [norm_smul,Real.norm_of_nonneg (div_pos a0 d).le,div_mul_cancel₀ _ d.ne']
    let b : I → E := fun l => (if l = i then u else 0) - (if l = k then u else 0)
    have q : Good r v ⟨v j,0,b⟩ := by
      refine ⟨one, by simp [b,Finset.sum_sub_distrib],?_⟩
      intro l
      apply small_split
      by_cases li : l = i
      · subst l
        simp [b,ne,e]
        linarith [show a ≤ r i - ‖v i-v j‖ from min_le_left _ _]
      by_cases lk : l = k
      · subst l
        simp [b,li,e]
        linarith [show a ≤ r k - ‖v k-v j‖ from min_le_right _ _]
      simp [b,li,lk,f l]
    have w := congrFun (congrArg Chart.b (h.unique q (centered one f))) i
    simp [symmetric,b,ne] at w
    rw [w,norm_zero] at e
    exact a0.ne e
  · rintro ⟨f,h⟩
    refine ⟨_,centered one f,?_⟩
    rintro ⟨y,t,b⟩ g
    obtain ⟨h1,h2⟩ := pinned z g
    change y = v j at h1
    change t = 0 at h2
    subst y t
    have eq : b = fun _ => 0 := by
      funext i
      rcases (f i).eq_or_lt with u|u
      · exact zero_on_surface (g.2.2 i) u
      have w : ∑ k, b k = 0 := g.2.1
      rw [Finset.sum_eq_single i] at w
      · exact w
      · intro k _ ne
        exact zero_on_surface (g.2.2 k) ((f k).eq_of_not_lt (fun v => ne (h k i v u)))
      · simp
    rw [eq]
    rfl

end JointReadout
