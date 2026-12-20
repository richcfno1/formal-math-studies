import UniformVolume

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

/-- The initial edge goes up for true and down for false. -/
def edge (up : Bool) (x z : ℝ) : Prop := if up then x < z else z < x

def state (up : Bool) (p : List Bool) (x : ℝ) (l : List ℝ) : ℝ :=
  if edge up x (l.headD 1) then indicator p x 1 l else 0

def mass (up : Bool) (p : List Bool) (x : ℝ) := vol p.length (state up p x)

theorem next_ne (x : ℝ) (l : List ℝ) (h : noTies x l 1) : x ≠ l.headD 1 := by
  cases l with
  | nil => exact h
  | cons => exact h.1

theorem peaks_next (x z : ℝ) (l : List ℝ) :
    peaks x (z::l) 1 = decide (x < z ∧ l.headD 1 < z) :: peaks z l 1 := by
  cases l <;> simp [peaks]

theorem state_split (p : List Bool) (x : ℝ) (l : List ℝ) :
    indicator p x 1 l = state false p x l + state true p x l := by
  rcases lt_trichotomy x (l.headD 1) with h|h|h
  · simp only [state,edge, Bool.false_eq_true, ite_false, ite_true, h, not_lt.mpr h.le, zero_add]
  · have hn : ¬ noTies x l 1 := fun ha => next_ne _ _ ha h
    simp [state,indicator,hn]
  · simp only [state,edge, Bool.false_eq_true, ite_false, ite_true, h, not_lt.mpr h.le, add_zero]

theorem state_integrable (up : Bool) (p : List Bool) (x : ℝ) (n : ℕ) :
    Integrable (fun u : Fin n → ℝ => state up p x (List.ofFn u)) (cube n) := by
  have hm : Measurable (fun u : Fin n → ℝ => (List.ofFn u).headD 1) := by
    cases n with
    | zero => simp only [List.ofFn_zero,List.headD_nil]; exact measurable_const
    | succ n =>
      simp only [List.ofFn_succ,List.headD_cons]; exact measurable_pi_apply _
  have he : MeasurableSet {u : Fin n → ℝ | edge up x ((List.ofFn u).headD 1)} := by
    cases up
    · exact measurableSet_lt hm measurable_const
    · exact measurableSet_lt measurable_const hm
  apply ((indicator_integrable p x 1).indicator he).congr
  exact Eventually.of_forall fun u => by simp only [state,Set.indicator, Set.mem_ofPred_eq]

theorem mass_split (p : List Bool) (x : ℝ) :
    vol p.length (indicator p x 1) = mass false p x + mass true p x := by
  rw [vol_eq_cube _ (indicator_integrable ..)]
  unfold mass
  rw [vol_eq_cube _ (state_integrable ..),vol_eq_cube _ (state_integrable ..),
    ← integral_add (state_integrable ..) (state_integrable ..)]
  exact integral_congr_ae (Eventually.of_forall fun _ => state_split ..)

theorem mass_integrable (up : Bool) (p : List Bool) :
    IntervalIntegrable (mass up p) volume 0 1 := by
  let T := ℝ × (Fin p.length → ℝ)
  let l := List.ofFn fun i : Fin p.length => fun z : T => z.2 i
  have hl : ∀ f ∈ l, Measurable f := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact (measurable_pi_apply i).comp measurable_snd
  have hm := indicator_measurable p (measurable_fst (α := ℝ) (β := Fin p.length → ℝ))
    (measurable_const (a := (1:ℝ))) hl
  simp only [l,List.map_ofFn,Function.comp_def] at hm
  have hhead : Measurable (fun u : Fin p.length → ℝ => (List.ofFn u).headD 1) := by
    generalize p.length = n
    cases n with
    | zero => simp only [List.ofFn_zero,List.headD_nil]; exact measurable_const
    | succ n => simp only [List.ofFn_succ,List.headD_cons]; exact measurable_pi_apply _
  have he : MeasurableSet {z : T | edge up z.1 ((List.ofFn z.2).headD 1)} := by
    cases up
    · exact measurableSet_lt (hhead.comp measurable_snd) measurable_fst
    · exact measurableSet_lt measurable_fst (hhead.comp measurable_snd)
  have hi : Integrable (fun z : T => indicator p z.1 1 (List.ofFn z.2))
      (unitLaw.prod (cube p.length)) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => indicator_bound ..)
  have hf : Integrable (fun z : T => state up p z.1 (List.ofFn z.2))
      (unitLaw.prod (cube p.length)) := by
    apply (hi.indicator he).congr
    exact Eventually.of_forall fun z => by simp only [state,Set.indicator,Set.mem_ofPred_eq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hvol : mass up p = fun x => ∫ l : Fin p.length → ℝ, state up p x (List.ofFn l) ∂cube p.length :=
    funext fun _ => vol_eq_cube _ (state_integrable ..)
  rw [hvol]
  exact hf.integral_prod_left

end
end Peak
