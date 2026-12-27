import Compulsory

noncomputable section
namespace Memory
variable {ι : Type*}

/-- A possibly asymmetric, subadditive cost of physical motion. -/
structure Toll where
  pay : ℝ → ℝ
  free : pay 0 = 0
  pos : ∀ x, 0 ≤ pay x
  split : ∀ x y, pay (x+y) ≤ pay x + pay y
  outward : ∀ {a b}, (0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0) → pay a ≤ pay b

namespace Toll
variable (C : Toll)

def cost (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | y::v => C.pay (y-x) + cost y v

theorem nonneg (x : ℝ) (w : List ℝ) : 0 ≤ C.cost x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons a _ ih => exact add_nonneg (C.pos _) (ih a)

theorem through (x a : ℝ) (u v : List ℝ) :
    C.pay (a-x) + C.cost a v ≤ C.cost x (u ++ a :: v) := by
  induction u generalizing x with
  | nil => exact le_rfl
  | cons b u ih =>
    have hs := C.split (b-x) (a-b)
    rw [show b-x+(a-b) = a-x by ring] at hs
    rw [List.cons_append,cost]
    linarith only [hs,ih b]

theorem optimal {x y : ℝ} {w v : List ℝ} (h : Traces x w y v) :
    C.cost x w ≤ C.cost y v := by
  induction h with
  | empty => exact C.nonneg _ _
  | @block x z zs y a u v he _ ih =>
    refine le_trans (add_le_add (C.outward ?_) ih) (C.through y a u v)
    rcases he with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

def length : Toll where
  pay := abs
  free := abs_zero
  pos := abs_nonneg
  split := abs_add_le
  outward := by
    rintro a b (⟨ha,h⟩|⟨h,ha⟩)
    · simpa [abs_of_nonneg ha,abs_of_nonneg (ha.trans h)]
    rw [abs_of_nonpos ha,abs_of_nonpos (h.trans ha)]
    linarith

def upward : Toll where
  pay a := max a 0
  free := max_self _
  pos _ := le_max_right ..
  split := by
    intro x y
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  outward := by
    rintro a b (⟨_,h⟩|⟨h,ha⟩)
    · exact max_le_max h le_rfl
    · rw [max_eq_right ha,max_eq_right (h.trans ha)]

def reverse : Toll where
  pay x := C.pay (-x)
  free := by simp [C.free]
  pos _ := C.pos _
  split := by intro x y; rw [neg_add]; exact C.split _ _
  outward := by
    rintro a b h
    apply C.outward
    rcases h with h|h
    · right; constructor <;> linarith
    · left; constructor <;> linarith

end Toll

def travel := Toll.length.cost

theorem travel_nil (x : ℝ) : travel x [] = 0 := rfl
theorem travel_cons (x a : ℝ) (v : List ℝ) :
    travel x (a :: v) = |a-x| + travel a v := rfl

theorem direct (x a : ℝ) (u v : List ℝ) :
    |a-x| + travel a v ≤ travel x (u ++ a :: v) := Toll.length.through x a u v


namespace Bank
variable {R : Bank ι}

namespace Tube
variable (T : R.Tube) {p : ι → ℝ} {x : ℝ} {w v : List ℝ}

theorem unique (hp : R.regular p) (hx : R.seated x p)
    (hw : T.Program p w) (hv : T.Program p v) : w = v := by
  have h := T.compulsory hw hp hx (T.writes hv)
  have e := T.compulsory hv hp hx (T.writes hw)
  exact h.equal_length (le_antisymm h.count e.count) rfl e

theorem all_costs (hp : R.regular p) (hx : R.seated x p)
    (hw : T.Program p w) (hv : T.done (R.run p v)) :
    w.length ≤ v.length ∧ ∀ C : Toll, C.cost x w ≤ C.cost x v :=
  ⟨(T.compulsory hw hp hx hv).count,fun C => C.optimal (T.compulsory hw hp hx hv)⟩

end Tube
end Bank
end Memory
