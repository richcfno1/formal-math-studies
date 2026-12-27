import Pegs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace DiskMetric

abbrev Series := ℤ → ℕ

def atom (d : ℤ) : ℕ := if d = 0 then 1 else 0

def layer (a : ℕ) (f : Series) (d : ℤ) :=
  f d + f (d-a) + f (d-2*a)

def stack : List ℕ → Series → Series
  | [],f => f
  | a :: l,f => layer a (stack l f)

def digits : List ℕ → List ℕ
  | [] => []
  | w :: l => digit w l :: digits l

def score (l : List ℕ) (p q : Peg) (x : State l) : ℤ :=
  (cap l : ℤ) + corner l x p - corner l x q

def average (l : List ℕ) (p q : Peg) (f : Series) (d : ℤ) :=
  ∑ x : State l, f (d - score l p q x)

theorem sum_three (p q : Peg) (h : p ≠ q) (f : Peg → ℕ) :
    ∑ i, f i = f p + f (third p q) + f q := by
  rw [Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> first | contradiction | simp [third]
  all_goals omega

theorem score_left (w : ℕ) (l : List ℕ) (p q : Peg) (h : p ≠ q) (x : State l) :
    score (w::l) p q (p,x) = score l p (third p q) x := by
  simp only [score,cap,corner,ite_true,h,ite_false,digit]
  omega

theorem score_right (w : ℕ) (l : List ℕ) (p q : Peg) (h : p ≠ q) (x : State l) :
    score (w::l) p q (q,x) = 2 * (digit w l : ℤ) + score l (third q p) q x := by
  simp only [score,cap,corner,ite_true,Ne.symm h,ite_false,digit]
  omega

theorem score_mid (w : ℕ) (l : List ℕ) (p q : Peg) (h : p ≠ q) (x : State l) :
    score (w::l) p q (third p q,x) = (digit w l : ℤ) + score l q p x := by
  have law : ∀ a b : Peg, a ≠ b → third a b ≠ a ∧ third a b ≠ b ∧
      third (third a b) a = b ∧ third (third a b) b = a := by decide
  obtain ⟨hp,hq,he,hf⟩ := law p q h
  simp only [score,cap,corner,hp,hq,ite_false,he,hf,digit]
  omega

theorem average_eq (l : List ℕ) (p q : Peg) (h : p ≠ q) (f : Series) :
    average l p q f = stack (digits l) f := by
  induction l generalizing p q with
  | nil =>
    funext d
    change (∑ x : Unit, f (d - 0)) = f d
    simp
  | cons w l ih =>
    funext d
    have hn : ∀ a b : Peg, a ≠ b → a ≠ third a b ∧ third b a ≠ b := by decide
    change (∑ x : Peg × State l, f (d - score (w::l) p q x)) = _
    rw [Fintype.sum_prod_type,sum_three p q h]
    simp only [score_left _ _ _ _ h,score_mid _ _ _ _ h,score_right _ _ _ _ h,← sub_sub]
    change average l p (third p q) f d + average l q p f (d-digit w l) +
      average l (third q p) q f (d-2*digit w l) = _
    rw [ih _ _ (hn _ _ h).1,ih _ _ h.symm,ih _ _ (hn _ _ h).2]
    rfl

def mass (l : List ℕ) := stack l (stack l atom)
def ties (l : List ℕ) (w : ℕ) :=
  ∑ x : State l, ∑ y : State l, if direct w l x y = via w l x y then 1 else (0 : ℕ)

theorem commute (a b : ℕ) (f : Series) :
    layer a (layer b f) = layer b (layer a f) := by
  funext d
  unfold layer
  rw [sub_right_comm d (a:ℤ) (b:ℤ),sub_right_comm d (a:ℤ) (2*b),
      sub_right_comm d (2*a) (b:ℤ),sub_right_comm d (2*a) (2*b)]
  omega

theorem stack_layer (l : List ℕ) (a : ℕ) (f : Series) :
    stack l (layer a f) = layer a (stack l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [stack,ih,commute,stack]

theorem mass_step (a : ℕ) (l : List ℕ) :
    mass (a::l) = layer a (layer a (mass l)) := by
  unfold mass
  rw [stack,stack,stack_layer]

theorem mass_append (l : List ℕ) (a : ℕ) :
    mass (l ++ [a]) = layer a (layer a (mass l)) := by
  induction l with
  | nil => exact mass_step a []
  | cons b l ih =>
    rw [List.cons_append,mass_step,ih,mass_step,commute b a,commute b a,
      commute b a,commute b a]

theorem spectrum (l : List ℕ) (w : ℕ) :
    ties l w = mass (digits l) ((cap l : ℤ)-w) := by
  unfold mass
  rw [← average_eq l 1 2 (by decide),← average_eq l 0 2 (by decide)]
  unfold ties average
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold atom score direct via
  split_ifs <;> omega

end DiskMetric
