import ExampleWidth

/-! The ordinary-width specialization of the sharp profile theorem,
together with a lower bound using the sizes of the coordinate layers. -/
namespace IdealWidth

variable {S : Set ℕ} {d : ℕ}

theorem width_bounds (hs : Numerical d S) :
    (∀ A, Admissible S 0 A → A.card ≤ centre (coords d S)) ∧
    (∀ B, budget (coords d S) B < {I | Normal S I}.ncard →
      ∃ A, Admissible S 0 A ∧ B < A.card) := by
  constructor
  · intro A h
    let f := coords d
    have hc := ordinary_width.mp h
    have hi : Set.InjOn f ↑A :=
      fun _ hx _ hy => coord_inj (closed hs (hc.1 _ hx)) (closed hs (hc.1 _ hy))
    rw [← Finset.card_image_iff.mpr hi]
    apply sperner
    · intro x hx
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hx
      exact cube_iff.mpr ((inclusion (closed hs (self_normal hs))
        (closed hs (h.1 I hI))).mp (contains (h.1 I hI)))
    · intro x hx y hy he
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hy
      have sub := (inclusion (closed hs (hc.1 J hJ)) (closed hs (hc.1 I hI))).mpr he
      rw [hc.2 J hJ I hI sub]
  · intro B hb
    by_contra! hn
    exact (capacity_bound hs hn).not_gt hb

theorem plain_centre (k : Vec (Fin d)) : profile 0 k = centre k := by
  let f := liftVec 0 (ι := Fin d)
  apply Finset.card_bij' (fun x _ i => x (some i)) (fun x _ => f x)
  · intro x hx
    obtain ⟨hl,he⟩ := layer_iff.mp hx
    have hz : x none = 0 := Nat.eq_zero_of_le_zero (hl none)
    refine layer_iff.mpr ⟨fun i => hl (some i),?_⟩
    rw [lift_weight,zero_add,decompose_weight,forget_coords,hz,zero_add] at he
    exact he
  · intro x hx
    obtain ⟨hl,he⟩ := layer_iff.mp hx
    refine layer_iff.mpr ⟨?_,?_⟩
    · intro i
      cases i with
      | none => exact le_rfl
      | some i => exact hl i
    · rw [show f = liftVec 0 by rfl,lift_weight,lift_weight,zero_add,zero_add,he]
  · intro x hx
    have hz : x none = 0 := Nat.eq_zero_of_le_zero ((layer_iff.mp hx).1 none)
    funext i
    cases i with
    | none => exact hz.symm
    | some => rfl
  · intro x _
    rfl

theorem width_envelope (hs : Numerical d S) (hd : 0 < d) :
    let q := genus S / d
    let r := genus S % d
    (∀ A, Admissible S 0 A → A.card ≤ centre (stair d q r)) ∧
    Numerical d (ordinary d q r) ∧ genus (ordinary d q r) = genus S ∧
    Exact (ordinary d q r) 0 (centre (stair d q r)) ∧
    (Attains S 0 (centre (stair d q r)) ↔
      S = ordinary d q r ∨ (d = 2 ∧ Flat (coords d S))) := by
  simpa only [plain_centre,true_and] using envelope hs hd 0

theorem multiplicity_one (hs : Numerical 0 S) (h : ℕ) : Exact S h 1 := by
  have he : S = Set.univ := Set.eq_univ_of_forall fun n =>
    multiple_mem (closed hs (self_normal hs)) (one_dvd n)
  have ho : ordinary 0 1 0 = Set.univ :=
    Set.eq_univ_of_forall fun n => Or.inl (one_dvd n)
  have hw : centre (liftVec h (stair 0 1 0)) = 1 := by
    let k := liftVec h (stair 0 1 0)
    refine le_antisymm (Finset.card_le_one.mpr ?_) (centre_pos k)
    intro x hx y hy
    have ht (z : Vec (Option (Fin 0))) : wt z = z none := by
      simp [wt]
      rfl
    funext i
    cases i with
    | none => exact (ht x).symm.trans (((layer_iff.mp hx).2.trans
        (layer_iff.mp hy).2.symm).trans (ht y))
    | some a => exact Fin.elim0 a
  have hx := extremal (q := 1) (d := 0) (by decide) le_rfl h
  rw [profile,hw,ho] at hx
  rwa [he]

end IdealWidth
