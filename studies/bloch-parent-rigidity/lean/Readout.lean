import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Coordinates for all eight effects with prescribed antipodal masses. -/

noncomputable section
namespace JointReadout

abbrev I := Fin 4

/-- t and d are the scalar and vector differences in each pair.
The vector sum is b and the scalar sum r is prescribed. -/
structure Table (E : Type) where
  t : I → ℝ
  d : I → E
  b : I → E

structure Chart (E : Type) where
  x : E
  t : ℝ
  b : I → E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

def split (r t : ℝ) (d b : E) : Prop :=
  ‖d + b‖ ≤ r + t ∧ ‖d - b‖ ≤ r - t

def contrast {F : Type} [AddCommGroup F] (u : I → F) : Fin 3 → F :=
  ![u 0 + u 1 - u 2 - u 3, u 0 - u 1 + u 2 - u 3, u 0 - u 1 - u 2 + u 3]

def vertices (a : Fin 3 → E) : I → E :=
  ![(1/4 : ℝ) • (a 0 + a 1 + a 2), (1/4 : ℝ) • (a 0 - a 1 - a 2),
    (1/4 : ℝ) • (-a 0 + a 1 - a 2), (1/4 : ℝ) • (-a 0 - a 1 + a 2)]

def Parent (r : I → ℝ) (a : Fin 3 → E) (P : Table E) : Prop :=
  (∑ i, r i) = 1 ∧ (∑ i, P.b i) = 0 ∧ contrast P.t = 0 ∧
  contrast P.d = a ∧ ∀ i, split (r i) (P.t i) (P.d i) (P.b i)

def Good (r : I → ℝ) (v : I → E) (c : Chart E) : Prop :=
  (∑ i, r i) = 1 ∧ (∑ i, c.b i) = 0 ∧
    ∀ i, split (r i) c.t (v i - c.x) (c.b i)

def table (v : I → E) (c : Chart E) : Table E :=
  ⟨fun _ => c.t, fun i => v i - c.x, c.b⟩

def symmetric (x : E) : Chart E := ⟨x, 0, fun _ => 0⟩

def Fits (r : I → ℝ) (v : I → E) (x : E) : Prop :=
  ∀ i, ‖v i - x‖ ≤ r i

theorem vertices_contrast (a : Fin 3 → E) : contrast (vertices a) = a := by
  funext i
  fin_cases i <;> simp [vertices, contrast] <;> module

theorem contrast_eq (u v : I → E) : contrast u = contrast v ↔ ∃ x, ∀ i, u i = v i - x := by
  constructor
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    simp [contrast] at a b c
    refine ⟨v 0 - u 0, ?_⟩
    intro i
    fin_cases i
    · simp
    · change u 1 = v 1 - (v 0 - u 0)
      linear_combination (norm := module) (-1/2 : ℝ) • b + (-1/2 : ℝ) • c
    · change u 2 = v 2 - (v 0 - u 0)
      linear_combination (norm := module) (-1/2 : ℝ) • a + (-1/2 : ℝ) • c
    · change u 3 = v 3 - (v 0 - u 0)
      linear_combination (norm := module) (-1/2 : ℝ) • a + (-1/2 : ℝ) • b
  · rintro ⟨x,e⟩
    funext i
    fin_cases i <;> simp [contrast, e] <;> module

theorem into_parent {c : Chart E} (h : Good r v c) :
    Parent r (contrast v) (table v c) := by
  refine ⟨h.1, h.2.1, ?_, (contrast_eq _ _).mpr ⟨c.x,fun _ => rfl⟩, h.2.2⟩
  funext i
  fin_cases i <;> simp [contrast,table]

theorem from_parent {P : Table E} (h : Parent r (contrast v) P) :
    ∃ c, Good r v c ∧ P = table v c := by
  obtain ⟨x,hx⟩ := (contrast_eq _ _).mp h.2.2.2.1
  have z : contrast (fun _ => (0:ℝ)) = 0 := by
    funext i
    fin_cases i <;> simp [contrast]
  obtain ⟨u,hu⟩ := (contrast_eq _ _).mp (h.2.2.1.trans z.symm)
  simp only [zero_sub] at hu
  refine ⟨⟨x,-u,P.b⟩, ⟨h.1, h.2.1, ?_⟩, ?_⟩
  · intro i
    simpa only [hu,hx] using h.2.2.2.2 i
  · exact congrArg₂ (fun t d => Table.mk t d P.b) (funext hu) (funext hx)

omit [InnerProductSpace ℝ E] in
theorem table_injective (v : I → E) : Function.Injective (table v) := by
  rintro ⟨x,t,b⟩ ⟨y,u,k⟩ h
  have e := congrFun (congrArg Table.d h) 0
  have j := congrFun (congrArg Table.t h) 0
  have q := congrArg Table.b h
  simp only [table,sub_right_inj] at e j q
  rw [e,j,q]

theorem split_norm {d b : E} {R t} (h : split R t d b) : ‖d‖ ≤ R := by
  have e := norm_add_le (d+b) (d-b)
  rw [show d+b+(d-b) = (2:ℝ) • d by module, norm_smul, Real.norm_of_nonneg (by norm_num)] at e
  linarith [h.1,h.2]

theorem fits {c : Chart E} (h : Good r v c) : Fits r v c.x :=
  fun i => split_norm (h.2.2 i)

omit [InnerProductSpace ℝ E] in
theorem centered (hr : ∑ i, r i = 1) (f : Fits r v x) : Good r v (symmetric x) := by
  refine ⟨hr, by simp [symmetric], ?_⟩
  intro i
  simp [symmetric,split,f i]

theorem balls (hr : ∑ i, r i = 1) :
    (∃ P, Parent r (contrast v) P) ↔ ∃ x, Fits r v x := by
  constructor
  · rintro ⟨P,h⟩
    obtain ⟨c,hc,_⟩ := from_parent h
    exact ⟨_,fits hc⟩
  · rintro ⟨x,f⟩
    exact ⟨_,into_parent (centered hr f)⟩

end JointReadout
