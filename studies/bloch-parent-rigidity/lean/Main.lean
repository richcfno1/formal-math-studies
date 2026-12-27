import Sharp
import Effects

/-! Observable correlations and the main tests. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

/-- Pair correlation coefficients at the center of the state ball.
The signs of the products of bits (2,3), (1,3), (1,2) on the four
pairs are exactly the three rows of the contrast map. -/
def corr (A : Outcomes E) := contrast (mass A)

def Calibrated (a : Fin 3 → E) (k : Fin 3 → ℝ) (A : Outcomes E) : Prop :=
  Observes (mass A) a A ∧ corr A = k

theorem eq_mass {p q : I → ℝ} (h : contrast p = contrast q)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) : p = q := by
  obtain ⟨x,e⟩ := (contrast_eq _ _).mp h
  have z : x = 0 := by
    simp only [e,Fin.sum_univ_four] at hp
    rw [Fin.sum_univ_four] at hq
    linarith
  funext i
  rw [e,z,sub_zero]

theorem calibrated_iff (one : ∑ i, r i = 1) (a : Fin 3 → E) (A : Outcomes E) :
    Calibrated a (contrast r) A ↔ Observes r a A := by
  constructor
  · rintro ⟨h,u⟩
    have e := eq_mass (p := mass A) u h.2.1 one
    rwa [e] at h
  · intro h
    exact ⟨by rwa [h.1], congrArg contrast h.1⟩

theorem test (hr : ∀ i, 0 ≤ r i) (one : ∑ i, r i = 1) (a : Fin 3 → E) :
    (∃ A, Calibrated a (contrast r) A) ↔ ∀ w, Prob w → score r (vertices a) w ≤ 0 := by
  rw [← certificate one hr,vertices_contrast]
  simp_rw [calibrated_iff one]
  exact ⟨fun ⟨_,h⟩ => ⟨_,fold_parent h⟩,fun ⟨_,h⟩ => ⟨_,effects_iff.mpr h⟩⟩

theorem unique (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) (a : Fin 3 → E) :
    (∃! A, Calibrated a (contrast r) A) ↔
    ∃ x w, Contact r (vertices a) x w ∧ Tight r (vertices a) x ∧
      ∑ i, ray r (vertices a) x i ≠ 0 := by
  rw [← rigidity hr one,vertices_contrast,← observed_rigidity]
  simp_rw [calibrated_iff one]

theorem missing [Nontrivial E] {j : I} (zero : r j = 0)
    (one : ∑ i, r i = 1) (a : Fin 3 → E) :
    (∃! A, Calibrated a (contrast r) A) ↔ Fits r (vertices a) (vertices a j) ∧
      ∀ i k, ‖vertices a i - vertices a j‖ < r i →
        ‖vertices a k - vertices a j‖ < r k → i = k := by
  rw [← pinned_rigidity one zero,vertices_contrast,← observed_rigidity]
  simp_rw [calibrated_iff one]

theorem observed_rate (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1)
    (h : ∃! A, Calibrated (contrast v) (contrast r) A) :
    ∃ x, Tight r v x ∧ ∑ i, ray r v x i ≠ 0 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ A, Calibrated (contrast (dimmed s v)) (contrast r) A →
      ∀ j, |A.p j - A.q j|^4 * ‖∑ i, ray r v x i‖^4 ≤ 1536 * (1-s) := by
  simp_rw [calibrated_iff one] at h
  have p := (observed_rigidity r (contrast v)).mp h
  obtain ⟨x,t,z,g⟩ := unique_rate (v := v) hr p
  refine ⟨x,t,z,?_⟩
  intro s hs h1 A hA j
  have a := (calibrated_iff one _ _).mp hA
  exact g s hs h1 (fold A) (fold_parent a) j

end JointReadout
