import Readout

/-! The operational eight-outcome model and the pair coordinates agree. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

/-- An affine effect on the Euclidean unit ball is specified by its
scalar and vector coefficients. Each sign class has two orientations. -/
structure Outcomes (E : Type) where
  p : I → ℝ
  q : I → ℝ
  y : I → E
  z : I → E

def positiveOnBall (a : ℝ) (b : E) : Prop :=
  ∀ u : E, ‖u‖ ≤ 1 → 0 ≤ a + inner ℝ b u

theorem ball_iff (a : ℝ) (b : E) : positiveOnBall a b ↔ ‖b‖ ≤ a := by
  constructor
  · intro h
    by_cases e : b = 0
    · simpa [e] using h 0 (by simp)
    have d := norm_pos_iff.mpr e
    have j : ‖- (‖b‖⁻¹ • b)‖ ≤ 1 := by
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr d).le,inv_mul_cancel₀ d.ne']
    have w := h _ j
    rw [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ d.ne'] at w
    linarith
  · intro h u hu
    have e := (abs_real_inner_le_norm b u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    linarith [(abs_le.mp e).1]

def fold (A : Outcomes E) : Table E :=
  ⟨fun i => A.p i - A.q i, fun i => A.y i - A.z i, fun i => A.y i + A.z i⟩

def expand (r : I → ℝ) (P : Table E) : Outcomes E :=
  ⟨fun i => (r i + P.t i)/2,fun i => (r i - P.t i)/2,
    fun i => (1/2 : ℝ) • (P.d i + P.b i),fun i => (1/2 : ℝ) • (P.b i - P.d i)⟩

def mass (A : Outcomes E) : I → ℝ := fun i => A.p i + A.q i

def Observes (r : I → ℝ) (a : Fin 3 → E) (A : Outcomes E) : Prop :=
  mass A = r ∧ (∑ i, (A.p i + A.q i)) = 1 ∧ (∑ i, (A.y i + A.z i)) = 0 ∧
  contrast (fun i => A.p i - A.q i) = 0 ∧ contrast (fun i => A.y i - A.z i) = a ∧
  ∀ i, positiveOnBall (A.p i) (A.y i) ∧ positiveOnBall (A.q i) (A.z i)

theorem fold_expand (r : I → ℝ) (P : Table E) : fold (expand r P) = P := by
  cases P
  simp only [fold,expand,Table.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> funext i
  · ring
  · module
  · module

theorem expand_fold (A : Outcomes E) : expand (mass A) (fold A) = A := by
  cases A
  simp only [fold,expand,mass,Outcomes.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i
  · ring
  · ring
  · module
  · module

theorem expand_mass (P : Table E) (r : I → ℝ) : mass (expand r P) = r := by
  funext i
  simp only [expand,mass]
  ring

theorem effects_iff {P : Table E} {a : Fin 3 → E} :
    Observes r a (expand r P) ↔ Parent r a P := by
  have e := fold_expand r P
  have j : ∀ i,
      (positiveOnBall ((expand r P).p i) ((expand r P).y i) ∧
        positiveOnBall ((expand r P).q i) ((expand r P).z i)) ↔
      split (r i) (P.t i) (P.d i) (P.b i) := by
    intro i
    simp only [ball_iff,expand,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      norm_sub_rev (P.b i),split]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  unfold Observes
  change mass (expand r P) = r ∧ (∑ i, mass (expand r P) i) = 1 ∧
    (∑ i, (fold (expand r P)).b i) = 0 ∧ contrast (fold (expand r P)).t = 0 ∧
    contrast (fold (expand r P)).d = a ∧ _ ↔ _
  simp only [e,expand_mass, j, true_and,Parent]

theorem fold_parent {A : Outcomes E} {a : Fin 3 → E} (ha : Observes r a A) :
    Parent r a (fold A) := by
  apply effects_iff.mp
  rwa [← ha.1, expand_fold, ha.1]

theorem observed_rigidity (r : I → ℝ) (a : Fin 3 → E) :
    (∃! A, Observes r a A) ↔ ∃! P, Parent r a P := by
  constructor
  · rintro ⟨A,h,u⟩
    refine ⟨fold A,fold_parent h,fun P hp => ?_⟩
    exact (fold_expand r P).symm.trans (congrArg fold (u _ (effects_iff.mpr hp)))
  · rintro ⟨P,h,u⟩
    refine ⟨expand r P,effects_iff.mpr h,fun A ha => ?_⟩
    rw [← u (fold A) (fold_parent ha),← ha.1,expand_fold]

end JointReadout
