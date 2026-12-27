import Ranges

noncomputable section
namespace Fusion
variable {ι : Type*}

inductive Draw : List (Window ι) → List (Action ι) → Prop
  | done : Draw [] []
  | cons {A : Window ι} {a : Action ι} {L U} (h : A.admits a) (v : Draw L U) :
      Draw (A::L) (a::U)

def totals : List (Action ι) → Action ι
  | [] => 0
  | a::U => a + totals U

def bounds : List (Window ι) → Window ι
  | [] => 0
  | A::L => A + bounds L

namespace Draw

theorem legal {L : List (Window ι)} {U} (h : Draw L U) : (bounds L).admits (totals U) := by
  induction h with
  | done => exact Window.at_zero.mpr rfl
  | cons ha _ ih => exact Window.combine ha ih

end Draw

theorem sums (L : List (Window ι)) (a : Action ι) :
    (bounds L).admits a ↔ ∃ U, Draw L U ∧ totals U = a := by
  refine ⟨?_,by rintro ⟨U,h,rfl⟩; exact h.legal⟩
  induction L generalizing a with
  | nil =>
    intro h
    exact ⟨[],.done,(Window.at_zero.mp h).symm⟩
  | cons A L ih =>
    intro h
    obtain ⟨b,c,hb,hc,rfl⟩ := Window.separate h
    obtain ⟨U,hU,rfl⟩ := ih c hc
    exact ⟨b::U,.cons hb hU,rfl⟩

variable [Fintype ι] (M : Mass ι)

def feed : List (Action ι) → (ι → ℝ) → (ι → ℝ)
  | [], y => y
  | a::U,y => feed U (prox M a.graph (y+a.bias))

def agrees (U : List (Action ι)) :=
  ∀ y, prox M (totals U).graph (y+(totals U).bias) = feed M U y

def reliable (L : List (Window ι)) := ∀ U, Draw L U → agrees M U

theorem commute_shift (y e : ι → ℝ) (q : Flow ι) :
    shift M y q + e = shift M (y+e) q := by
  funext i
  simp only [shift,Pi.add_apply]
  ring

theorem thread (U : List (Action ι)) (y : ι → ℝ) :
    ∃ q, (totals U).graph.box q ∧ y + (totals U).bias = shift M (feed M U y) q := by
  induction U generalizing y with
  | nil =>
    refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    change y + 0 = shift M y 0
    funext i
    simp [shift,divg]
  | cons a U ih =>
    obtain ⟨q,hq⟩ := optimal_flow M a.graph (y+a.bias)
    obtain ⟨r,hr,he⟩ := ih (prox M a.graph (y+a.bias))
    refine ⟨q+r,overlay a.graph _ q r hq.1.1 hr,?_⟩
    change y + (a.bias+(totals U).bias) = _
    rw [feed,← chain_shift,← he,← commute_shift,← hq.2,add_assoc]

end Fusion
