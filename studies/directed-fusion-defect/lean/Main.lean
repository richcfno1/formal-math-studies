import Masking

noncomputable section
namespace Fusion
variable {ι : Type*}

variable [Fintype ι] (M : Mass ι)

def clearance (A T : Window ι) :=
  ∀ i j, edge A.graph.hi i j →
    T.noise.e i + T.noise.e j ≤ margin M (T.graph.hostile i j) i j

def inspect : List (Window ι) → Prop
  | [] => True
  | A::L => clearance M A (bounds L) ∧ inspect L

/-- Test a whole uncertain composition against the joint proximal map
with the same realized capacities and all biases added at the input. -/
theorem uncertain (L : List (Window ι)) : reliable M L ↔ inspect M L := by
  induction L with
  | nil =>
    refine ⟨fun _ => trivial,?_⟩
    intro _ U h y
    cases h
    change prox M 0 (y+0) = y
    rw [add_zero,base]
  | cons A L ih =>
    rw [reduction,secure_iff,inspect,ih]
    rfl

theorem failure (L : List (Window ι)) :
    ¬inspect M L ↔ ∃ U y, Draw L U ∧
      objective M (totals U).graph (y+(totals U).bias)
        (prox M (totals U).graph (y+(totals U).bias)) <
      objective M (totals U).graph (y+(totals U).bias) (feed M U y) := by
  rw [← uncertain]
  constructor
  · intro h
    unfold reliable agrees at h
    push Not at h
    obtain ⟨U,hU,y,he⟩ := h
    refine ⟨U,y,hU,lt_of_not_ge fun hb => he ((minimizing ..).mp ?_)⟩
    exact fun z => hb.trans (optimal M _ _ z)
  rintro ⟨U,y,hU,ha⟩ h
  rw [h U hU y] at ha
  exact lt_irrefl _ ha

end Fusion
