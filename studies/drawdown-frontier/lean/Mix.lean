import Trees

/-! Mix first transitions so that randomization costs no time. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

theorem tree_convex : Convex ℝ {K | Attain h B t m x K} := by
  intro A ha C hc a b ha0 hb0 hab
  change Attain h B t m x A at ha
  change Attain h B t m x C at hc
  change Attain h B t m x _
  cases t with
  | zero =>
    rw [Attain] at ha hc ⊢
    rw [ha.2, hc.2, ← add_smul, hab, one_smul]
    exact ⟨ha.1, rfl⟩
  | succ n =>
    rw [Attain] at ha hc ⊢
    obtain ⟨s, I, iI, w, y, P, hw, sw, ew, hp, rfl⟩ := ha
    obtain ⟨_, J, iJ, v, z, Q, hv, sv, ev, hq, rfl⟩ := hc
    refine ⟨s, I ⊕ J, inferInstance, Sum.elim (fun i => a * w i) (fun j => b * v j),
      Sum.elim y z, Sum.elim P Q, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact mul_nonneg ha0 (hw i)
      · exact mul_nonneg hb0 (hv j)
    · simp [Fintype.sum_sum_type, ← Finset.mul_sum, sw, sv, hab]
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc,
        ← Finset.mul_sum, ew, ev, ← add_mul, hab, one_mul]
    · rintro (i | j)
      · exact hp i
      · exact hq j
    · funext F
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fork, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]

theorem implement (f : Floor h B) (s : State h B m x)
    (a : L ∈ convexHull ℝ (family h B t m x)) : Attain h B t m x L := by
  refine convexHull_min ?_ tree_convex a
  rintro _ ⟨p, rfl, v, rfl⟩
  exact ladder_tree f s v

theorem floor_hull (a : L ∈ convexHull ℝ (family h B t m (h m))) :
    L = freeze t m := by
  refine convexHull_min ?_ (convex_singleton (freeze t m)) a
  rintro _ ⟨p, rfl, _, rfl⟩
  change ladder h m (h m) p = _
  cases p with
  | nil => rfl
  | cons z p =>
    funext F
    simp [ladder, win]

end RecordLaw
