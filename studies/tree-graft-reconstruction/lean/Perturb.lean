import Backbone

/-!
A one-sided perturbation controls both coordinates of the apex. The site
locations can change together with the recorded upper bounds.
-/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)

variable [Fintype I] [Nonempty I] (U W : Profile X I)

def loss (p q : Bud X) := T.d p.z q.z + |p.h-q.h|

def drift (ε : ℝ) : Prop :=
  ∀ i, T.d (U.site i) (W.site i) + W.cap i ≤ U.cap i + ε

theorem shifted_cone {ε : ℝ} (hd : drift T U W ε) :
    T.d (apex T U).z (apex T W).z + (apex T W).h ≤ (apex T U).h + ε := by
  let q : Bud X := ⟨(apex T W).z, (apex T W).h - ε⟩
  have hf : fits T U q := by
    intro i
    have hw := (apex_optimal T W).1 i
    unfold reach at hw
    change T.d (apex T W).z (U.site i) + ((apex T W).h - ε) ≤ U.cap i
    linarith [hd i, T.triangle (apex T W).z (W.site i) (U.site i),
      T.symm (U.site i) (W.site i)]
  have h := (cone_iff T U q).mp hf
  dsimp [q] at h
  linarith

theorem lipschitz {ε : ℝ} (hd : ∀ i,
    T.d (U.site i) (W.site i) + |U.cap i - W.cap i| ≤ ε) :
    loss T (apex T U) (apex T W) ≤ ε := by
  have h := shifted_cone T U W (ε := ε) (by
    intro i
    linarith [hd i, neg_le_abs (U.cap i - W.cap i)])
  have k := shifted_cone T W U (ε := ε) (by
    intro i
    linarith [hd i, le_abs_self (U.cap i - W.cap i), T.symm (U.site i) (W.site i)])
  rw [T.symm] at k
  unfold loss
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith

theorem gap_change (p q u v : Bud X) :
    |gap T p q - gap T u v| ≤ loss T p u + loss T q v := by
  have hd := T.triangle p.z u.z q.z
  have hd' := T.triangle u.z p.z v.z
  have h₁ := T.triangle u.z v.z q.z
  have h₂ := T.triangle p.z q.z v.z
  rw [T.symm v.z q.z] at h₁
  rw [T.symm u.z p.z] at hd'
  unfold gap loss
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (p.h-u.h), neg_le_abs (q.h-v.h)]
  · linarith [le_abs_self (p.h-u.h), le_abs_self (q.h-v.h)]

theorem exact_cone_loss {p : Bud X} (hp : fits T U p) :
    loss T (apex T U) p ≤ 2*((apex T U).h - p.h) := by
  have h := (cone_iff T U _).mp hp
  unfold loss
  rw [abs_of_nonneg (by linarith [T.nonneg (apex T U).z p.z] :
    0 ≤ (apex T U).h - p.h)]
  linarith

/-- The coordinate loss equals the largest discrepancy against all possible anchors. -/
theorem loss_iff (p q : Bud X) (δ : ℝ) :
    loss T p q ≤ δ ↔ ∀ a, |reach T p a - reach T q a| ≤ δ := by
  unfold loss reach
  constructor
  · intro h a
    rw [abs_le]
    constructor <;> linarith [T.triangle p.z q.z a, T.triangle q.z p.z a, T.symm q.z p.z,
      le_abs_self (p.h-q.h), neg_le_abs (p.h-q.h)]
  · intro h
    have ha := abs_le.mp (h p.z)
    have hb := abs_le.mp (h q.z)
    rw [T.self, T.symm q.z p.z] at ha
    rw [T.self] at hb
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith

/-- Two tight sites for each apex already suffice in the observation space. -/
theorem finite_loss (site : I → X) (u v : I → ℝ) (δ : ℝ) :
    loss T (apex T (Profile.mk site u)) (apex T (Profile.mk site v)) ≤ δ ↔
      ∀ i, |reach T (apex T (Profile.mk site u)) (site i) -
            reach T (apex T (Profile.mk site v)) (site i)| ≤ δ := by
  let A := apex T (Profile.mk site u)
  let B := apex T (Profile.mk site v)
  refine ⟨fun h i => (loss_iff T _ _ _).mp h _, ?_⟩
  intro h
  have hb : fits T (Profile.mk site u) ⟨B.z, B.h - δ⟩ := by
    intro i
    have ha := (apex_optimal T (Profile.mk site u)).1 i
    have hh := (abs_le.mp (h i)).1
    change reach T A (site i) ≤ u i at ha
    change -δ ≤ reach T A (site i) - reach T B (site i) at hh
    change T.d B.z (site i) + (B.h - δ) ≤ u i
    unfold reach at ha hh
    linarith
  have ha : fits T (Profile.mk site v) ⟨A.z, A.h - δ⟩ := by
    intro i
    have hb' := (apex_optimal T (Profile.mk site v)).1 i
    have hh := (abs_le.mp (h i)).2
    change reach T B (site i) ≤ v i at hb'
    change reach T A (site i) - reach T B (site i) ≤ δ at hh
    change T.d A.z (site i) + (A.h - δ) ≤ v i
    unfold reach at hb' hh
    linarith
  have hx : T.d A.z B.z + (B.h-δ) ≤ A.h := (cone_iff _ _ _).mp hb
  have hy : T.d B.z A.z + (A.h-δ) ≤ B.h := (cone_iff _ _ _).mp ha
  rw [T.symm] at hy
  change T.d A.z B.z + |A.h-B.h| ≤ δ
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith

end Graft
