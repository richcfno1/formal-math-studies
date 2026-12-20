import Angles

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

/-- Tiny rational endpoints, stored without reduction. -/
structure Band where
  l : ℕ
  a : ℕ
  r : ℕ
  b : ℕ
  deriving Repr

def Band.mem (I : Band) (z : ℝ) :=
  0 < I.a ∧ 0 < I.b ∧ 0 ≤ z ∧ z ≤ 1 ∧ I.l ≤ I.a*z ∧ I.b*z ≤ I.r

def Band.put (I : Band) (s : Bool) : Band :=
  if s then ⟨I.b,I.b+I.r,I.a,I.a+I.l⟩
  else ⟨I.l,I.a+I.l,I.r,I.b+I.r⟩

def unit : Band := ⟨0,1,1,1⟩

theorem branch_unit {t : ℝ} (s : Bool) (h : t ∈ Set.Icc (0:ℝ) 1) :
    branch s t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨z,_⟩ := h
  cases s <;> simp only [branch,Set.mem_Icc,Bool.false_eq_true,↓reduceIte]
  all_goals exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 1+t)).mpr (by linarith)⟩

theorem Band.transform {I : Band} {z : ℝ} (h : I.mem z) (s : Bool) :
    (I.put s).mem (branch s z) := by
  obtain ⟨p,q,e,f,l,r⟩ := h
  obtain ⟨u,v⟩ := branch_unit s ⟨e,f⟩
  have pos : 0 < 1+z := by positivity
  refine ⟨?_,?_,u,v,?_,?_⟩
  · cases s <;> simp only [put,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases s <;> simp only [put,Bool.false_eq_true,↓reduceIte] <;> omega
  all_goals
    cases s <;> simp only [put,branch,Bool.false_eq_true,↓reduceIte,Nat.cast_add]
    all_goals field_simp; linarith

def transport : List Bool → ℝ → ℝ
  | [], z => z
  | s::w, z => branch s (transport w z)

def bands : List Bool → Band → Band
  | [], I => I
  | s::w,I => (bands w I).put s

def walk (N : Node) : List Bool → Node
  | [] => N
  | s::w => walk (N.step s) w

theorem transport_band {I : Band} {z : ℝ} (h : I.mem z) (w : List Bool) :
    (bands w I).mem (transport w z) := by
  induction w with
  | nil => exact h
  | cons s w ih => exact Band.transform ih s

theorem transport_unit (w : List Bool) {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    transport w z ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact h
  | cons s w ih => exact branch_unit s ih

theorem branch_cont (s : Bool) : ContinuousOn (branch s) (Set.Icc (0:ℝ) 1) := by
  have e : ∀ t ∈ Set.Icc (0:ℝ) 1, 1+t ≠ 0 := by
    intro t ht
    linarith [ht.1]
  cases s
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) e
  · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) e

theorem transport_fixed (w : List Bool) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, transport w z = z := by
  have cont : ContinuousOn (transport w) (Set.Icc (0:ℝ) 1) := by
    induction w with
    | nil => exact continuousOn_id
    | cons s w ih =>
      exact (branch_cont s).comp ih (fun _ h => transport_unit w h)
  have l := transport_unit w (Set.left_mem_Icc.mpr (zero_le_one (α:=ℝ)))
  have r := transport_unit w (Set.right_mem_Icc.mpr (zero_le_one (α:=ℝ)))
  obtain ⟨z,e,u⟩ := intermediate_value_Icc zero_le_one
    (continuousOn_id.sub cont) (show (0:ℝ) ∈ _ from
      ⟨by change 0 - transport w 0 ≤ (0:ℝ); linarith [l.1],
       by change (0:ℝ) ≤ 1 - transport w 1; linarith [r.2]⟩)
  exact ⟨z,e,(sub_eq_zero.mp u).symm⟩

def enclosure (w : List Bool) : Band := bands w (bands w unit)

theorem periodic_band {w : List Bool} {z : ℝ} (e : z ∈ Set.Icc (0:ℝ) 1)
    (fix : transport w z = z) : (enclosure w).mem z := by
  have h : unit.mem z := by simp [unit,Band.mem,e.1,e.2]
  have w2 := transport_band (transport_band h w) w
  rw [fix,fix] at w2
  exact w2

end Node

end
end Balance
