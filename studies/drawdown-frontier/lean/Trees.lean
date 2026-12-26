import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Laws of future running records on finite martingale trees. -/

noncomputable section
namespace RecordLaw

abbrev Payoff := List ℝ → ℝ
abbrev Law := Payoff → ℝ

def Floor (h : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ m, 0 < m → m ≤ B → h m < m

def State (h : ℝ → ℝ) (B m x : ℝ) : Prop :=
  0 < m ∧ m ≤ B ∧ h m ≤ x ∧ x ≤ m

def freeze (t : ℕ) (m : ℝ) : Law := fun F => F (List.replicate t m)

def push (z : ℝ) (L : Law) : Law := fun F => L (fun u => F (z :: u))

def fork {I : Type} [Fintype I] (m : ℝ) (w y : I → ℝ) (L : I → Law) : Law :=
  fun F => ∑ i, w i * push (max m (y i)) (L i) F

/-- Each branch may have its own continuation and finite branching degree.
The same successor wealth may occur several times with different continuations. -/
def Attain (h : ℝ → ℝ) (B : ℝ) : ℕ → ℝ → ℝ → Law → Prop
  | 0, m, x, L => State h B m x ∧ L = freeze 0 m
  | t+1, m, x, L => State h B m x ∧
      ∃ (I : Type) (_ : Fintype I) (w y : I → ℝ) (K : I → Law),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i * y i) = x ∧
        (∀ i, Attain h B t (max m (y i)) (y i) (K i)) ∧ L = fork m w y K

def Plan (B : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | m, z :: p => m ≤ z ∧ z ≤ B ∧ Plan B z p

def win (h : ℝ → ℝ) (m x z : ℝ) := (x - h m) / (z - h m)

/-- Follow the next target or drop to the floor and stay there. -/
def ladder (h : ℝ → ℝ) : ℝ → ℝ → List ℝ → Law
  | m, _, [] => freeze 0 m
  | m, x, z :: p => fun F =>
      win h m x z * push z (ladder h z z p) F +
        (1 - win h m x z) * freeze (p.length+1) m F

def family (h : ℝ → ℝ) (B : ℝ) (n : ℕ) (m x : ℝ) : Set Law :=
  {L | ∃ p, p.length = n ∧ Plan B m p ∧ L = ladder h m x p}

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

theorem current (a : Attain h B t m x L) : State h B m x := by
  cases t <;> rw [Attain] at a <;> exact a.1

theorem constant_tree (s : State h B m x) (n : ℕ) :
    Attain h B n m x (freeze n m) := by
  induction n with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    rw [Attain]
    refine ⟨s, Unit, inferInstance, fun _ => 1, fun _ => x, fun _ => freeze n m,
      fun _ => zero_le_one, by simp, by simp, ?_, ?_⟩
    · simpa [max_eq_left s.2.2.2] using fun (_ : Unit) => ih
    · funext F
      simp [fork, push, freeze, max_eq_left s.2.2.2, List.replicate_succ]

theorem win_bounds (f : Floor h B) (s : State h B m x) {z} (hz : m ≤ z) :
    0 ≤ win h m x z ∧ win h m x z ≤ 1 := by
  have d := sub_pos.mpr ((f _ s.1 s.2.1).trans_le hz)
  exact ⟨div_nonneg (sub_nonneg.mpr s.2.2.1) d.le,
    (div_le_one d).mpr (sub_le_sub (s.2.2.2.trans hz) le_rfl)⟩

theorem ladder_tree (f : Floor h B) (s : State h B m x) {p} (v : Plan B m p) :
    Attain h B p.length m x (ladder h m x p) := by
  induction p generalizing m x with
  | nil => exact ⟨s, rfl⟩
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    have fm := f _ s.1 s.2.1
    have z0 := s.1.trans_le lo
    have a := ih (m := z) (x := z) ⟨z0, hi, (f _ z0 hi).le, le_rfl⟩ vp
    have b := constant_tree (m := m) (x := h m) (h := h) (B := B)
      ⟨s.1, s.2.1, le_rfl, fm.le⟩ p.length
    obtain ⟨w0, w1⟩ := win_bounds f s lo
    rw [List.length_cons, Attain]
    refine ⟨s, Bool, inferInstance, fun i => if i then win h m x z else 1 - win h m x z,
      fun i => if i then z else h m, fun i => if i then ladder h z z p else freeze p.length m,
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · exact sub_nonneg.mpr w1
      · exact w0
    · simp
    · have d := sub_pos.mpr (fm.trans_le lo)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, win]
      field_simp
      ring
    · rintro (_ | _) <;> simp [max_eq_left fm.le, max_eq_right lo, a, b]
    · funext F
      simp [fork, ladder, max_eq_left fm.le, max_eq_right lo,
        push, freeze, List.replicate_succ]

end RecordLaw
