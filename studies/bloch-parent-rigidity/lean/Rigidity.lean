import Rays

/-! Uniqueness of the full eight effects, without imposing an antipodal symmetry. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

omit [InnerProductSpace ℝ E] in
theorem small_split {d b : E} {R t : ℝ} (h : ‖d‖ + ‖b‖ + |t| ≤ R) :
    split R t d b := by
  constructor
  · linarith [norm_add_le d b,neg_le_abs t]
  · linarith [norm_sub_le d b,le_abs_self t]

theorem free_t (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) (f : Fits r v x)
    (j : I) (hj : ‖v j - x‖ < r j) :
    ∃ t : ℝ, 0 < t ∧ ∃ b, Good r v ⟨x,t,b⟩ := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let t := min (r k) ((r j - ‖v j - x‖) / 6)
  have ht : 0 < t := lt_min (hr k) (by linarith)
  have tl (i : I) : |t| ≤ r i :=
    (abs_of_pos ht).le.trans ((min_le_left _ _).trans (hk i (Finset.mem_univ i)))
  let a := ray r v x
  let z := ∑ i, a i
  refine ⟨t,ht,fun i => t • (a i - if i = j then z else 0),one,?_,?_⟩
  · simp [← Finset.smul_sum,Finset.sum_sub_distrib,z]
  intro i
  change split (r i) t (v i-x) (t • (a i - if i = j then z else 0))
  by_cases e : i = j
  · subst i
    rw [ite_eq_left rfl]
    have b (i : I) : ‖a i‖ ≤ 1 := by
      unfold a ray
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,inv_mul_le_iff₀ (hr i),mul_one]
      exact f i
    have bz : ‖z‖ ≤ 4 :=
      (norm_sum_le _ a).trans ((Finset.sum_le_sum (fun i _ => b i)).trans_eq (by simp [I]))
    apply small_split
    rw [norm_smul,Real.norm_eq_abs, abs_of_pos ht]
    have u : ‖a j - z‖ ≤ 5 := by linarith [norm_sub_le (a j) z,b j]
    linarith [mul_le_mul_of_nonneg_left u ht.le,
      show t ≤ (r j - ‖v j - x‖) / 6 from min_le_right _ _]
  rw [ite_eq_right e,sub_zero]
  exact along_ray (hr i) (f i) (tl i)

theorem parent_unique_iff (v : I → E) (r : I → ℝ) :
    (∃! P, Parent r (contrast v) P) ↔ ∃! c, Good r v c := by
  constructor
  · rintro ⟨P,h,u⟩
    obtain ⟨c,g,rfl⟩ := from_parent h
    exact ⟨c,g,fun _ k => table_injective _ (u _ (into_parent k))⟩
  · rintro ⟨c,h,u⟩
    refine ⟨_,into_parent h,?_⟩
    intro P g
    obtain ⟨d,k,rfl⟩ := from_parent g
    rw [u d k]

theorem no_t {c : Chart E} (h : ∃! a, Good r v a) (g : Good r v c) : c.t = 0 := by
  have e := h.unique g (centered g.1 (fits g))
  exact congrArg Chart.t e

theorem rigidity (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) :
    (∃! P, Parent r (contrast v) P) ↔
    ∃ x w, Contact r v x w ∧ Tight r v x ∧ ∑ i, ray r v x i ≠ 0 := by
  rw [parent_unique_iff]
  constructor
  · intro h
    have all (y) (f : Fits r v y) : Tight r v y := by
      intro i
      refine (f i).eq_of_not_lt ?_
      intro lt
      obtain ⟨t,ht,b,g⟩ := free_t hr one f i lt
      exact ht.ne' (no_t h g)
    obtain ⟨c,g⟩ := h.exists
    have a := all c.x (fits g)
    rcases alternative (fits g) with ⟨w,hw⟩|⟨y,hy⟩
    · refine ⟨c.x,w,hw,a,?_⟩
      intro z
      obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      have u : Good r v ⟨c.x,r k,fun i => r k • ray r v c.x i⟩ :=
        (radial_iff hr one a).mpr ⟨fun i => (abs_of_pos (hr k)).le.trans
          (hk i (Finset.mem_univ i)),rfl,by rw [z,smul_zero]⟩
      exact (hr k).ne' (no_t h u)
    exact ((hy 0).ne (all y (fun i => (hy i).le) 0)).elim
  · rintro ⟨x,w,hw,tight,z⟩
    refine ⟨_,centered one hw.2.2.1,?_⟩
    rintro ⟨y,t,b⟩ g
    have e : y = x := single_center hw (fits g)
    subst y
    obtain ⟨_,rfl,u⟩ := (radial_iff hr one tight).mp g
    have eq := (smul_eq_zero.mp u).resolve_right z
    subst t
    simp [symmetric]

end JointReadout
