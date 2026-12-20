import Base

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

def unitLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
def cube (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unitLaw

instance unitLaw_prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ioc]

instance cube_prob (n : ℕ) : IsProbabilityMeasure (cube n) := by
  unfold cube
  infer_instance

instance unitLaw_null : NullSingletonClass unitLaw := by
  unfold unitLaw
  infer_instance

def splitFirst (n : ℕ) : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

theorem splitFirst_mp (n : ℕ) :
    MeasurePreserving (splitFirst n) (cube (n+1)) (unitLaw.prod (cube n)) :=
  measurePreserving_piFinSuccAbove (fun _ => unitLaw) 0

theorem splitFirst_list {n : ℕ} (x : ℝ) (y : Fin n → ℝ) :
    List.ofFn ((splitFirst n).symm (x,y)) = x :: List.ofFn y := by
  simp [splitFirst, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem vol_eq_cube {n : ℕ} (F : List ℝ → ℝ)
    (h : Integrable (fun x : Fin n → ℝ => F (List.ofFn x)) (cube n)) :
    vol n F = ∫ x : Fin n → ℝ, F (List.ofFn x) ∂cube n := by
  induction n generalizing F with
  | zero => simp [vol]
  | succ n ih =>
    have mp := MeasurePreserving.symm _ (splitFirst_mp n)
    have form (u : ℝ × (Fin n → ℝ)) :
        List.ofFn ((splitFirst n).symm u) = u.1 :: List.ofFn u.2 := splitFirst_list u.1 u.2
    have h' : Integrable (fun u : ℝ × (Fin n → ℝ) => F (u.1 :: List.ofFn u.2))
        (unitLaw.prod (cube n)) := by
      simpa only [Function.comp_def,form] using mp.integrable_comp_of_integrable h
    rw [vol,intervalIntegral.integral_of_le zero_le_one,
      ← mp.integral_comp' (fun x => F (List.ofFn x))]
    simp only [form]
    rw [integral_prod _ h']
    exact integral_congr_ae (h'.prod_right_ae.mono fun x hx => ih (fun l => F (x::l)) hx)

theorem indicator_bound (p : List Bool) (x y : ℝ) (l : List ℝ) :
    ‖indicator p x y l‖ ≤ 1 := by
  unfold indicator
  split <;> simp

variable {X : Type} [MeasurableSpace X] {x y : X → ℝ}

theorem noTies_measurable (hx : Measurable x) (hy : Measurable y)
    {l : List (X → ℝ)} (hl : ∀ f ∈ l, Measurable f) :
    MeasurableSet {u | noTies (x u) (l.map fun f => f u) (y u)} := by
  induction l generalizing x with
  | nil => exact (measurableSet_eq_fun hx hy).compl
  | cons a l ih =>
    have ha := hl a (by simp)
    exact (measurableSet_eq_fun hx ha).compl.inter (ih ha (fun f hf => hl f (by simp [hf])))

theorem onePeak_measurable {a : X → ℝ} (hx : Measurable x) (hy : Measurable y)
    (ha : Measurable a) (b : Bool) :
    MeasurableSet {u | decide (x u < a u ∧ y u < a u) = b} := by
  have m := (measurableSet_lt hx ha).inter (measurableSet_lt hy ha)
  cases b
  · simp only [decide_eq_false_iff_not]
    exact m.compl
  · simp only [decide_eq_true_iff]
    exact m

theorem peaks_measurable (hx : Measurable x) (hy : Measurable y)
    {l : List (X → ℝ)} (hl : ∀ f ∈ l, Measurable f) (p : List Bool) :
    MeasurableSet {u | peaks (x u) (l.map fun f => f u) (y u) = p} := by
  induction l generalizing x p with
  | nil => cases p <;> simp [peaks]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' (f) (hf : f ∈ l) := hl f (by simp [hf])
    cases p with
    | nil => cases l <;> simp [peaks]
    | cons b p =>
      cases l with
      | nil =>
        cases p with
        | nil =>
          simp only [List.map,peaks,List.cons.injEq,and_true]
          exact onePeak_measurable hx hy ha b
        | cons => simp [peaks]
      | cons d l =>
        simp only [List.map,peaks,List.cons.injEq]
        exact (onePeak_measurable hx (hl' d (by simp)) ha b).inter (ih ha hl' p)

theorem indicator_measurable (p : List Bool) (hx : Measurable x) (hy : Measurable y)
    {l : List (X → ℝ)} (hl : ∀ f ∈ l, Measurable f) :
    Measurable fun u => indicator p (x u) (y u) (l.map fun f => f u) := by
  unfold indicator
  exact Measurable.ite ((noTies_measurable hx hy hl).inter (peaks_measurable hx hy hl p))
    measurable_const measurable_const

theorem indicator_integrable {n : ℕ} (p : List Bool) (a b : ℝ) :
    Integrable (fun x : Fin n → ℝ => indicator p a b (List.ofFn x)) (cube n) := by
  let l := List.ofFn (fun i : Fin n => fun x : Fin n → ℝ => x i)
  have hl : ∀ f ∈ l, Measurable f := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact measurable_pi_apply i
  have m := indicator_measurable p (measurable_const (a := a))
    (measurable_const (a := b)) hl
  simp only [l,List.map_ofFn,Function.comp_def] at m
  exact (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable
    (Eventually.of_forall fun _ => indicator_bound ..)

end
end Peak
