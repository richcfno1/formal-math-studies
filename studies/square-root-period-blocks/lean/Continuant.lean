import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Center

/-- Integer continuant matrix, stored in row-major order. -/
structure M where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
deriving DecidableEq, Repr

def unitM : M := ⟨1,0,0,1⟩

def symbol (d : ℤ) : M := ⟨d,1,1,0⟩

def mul (A B : M) : M :=
  ⟨A.p*B.p+A.q*B.r, A.p*B.q+A.q*B.s, A.r*B.p+A.s*B.r, A.r*B.q+A.s*B.s⟩

def tr (A : M) : M := ⟨A.p,A.r,A.q,A.s⟩

def det (A : M) := A.p*A.s-A.q*A.r

def mat : List ℤ → M
  | [] => unitM
  | d :: w => mul (symbol d) (mat w)

def good (w : List ℤ) := ∀ d ∈ w, 0 < d

def copies (w : List ℤ) (k : ℕ) := (List.replicate k w).flatten

def balance (A : M) := A.p-A.q-A.r-A.s

theorem mul_assocM (A B C : M) : mul (mul A B) C = mul A (mul B C) := by
  simp only [mul,M.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem mul_unit (A : M) : mul A unitM = A := by simp [mul,unitM]

theorem unit_mul (A : M) : mul unitM A = A := by simp [mul,unitM]

theorem mat_append (v w : List ℤ) : mat (v++w) = mul (mat v) (mat w) := by
  induction v with
  | nil => simp [mat,unit_mul]
  | cons d v ih => simp [mat,ih,mul_assocM]

theorem tr_mul (A B : M) : tr (mul A B) = mul (tr B) (tr A) := by
  simp [mul,tr,mul_comm]

theorem mat_reverse (w : List ℤ) : mat w.reverse = tr (mat w) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [mat_append,mat,mul_unit,ih,tr_mul]; rfl

theorem unimodular (w : List ℤ) : det (mat w)^2=1 := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have he : det (mat (d::w)) = -det (mat w) := by simp [mat,det,mul,symbol]; ring
    rw [he,neg_sq,ih]

theorem app_good {v w : List ℤ} (hv : good v) (hw : good w) : good (v++w) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hv d) (hw d)

theorem bounds {w : List ℤ} (h : good w) :
    0 < (mat w).p ∧ 0 ≤ (mat w).q ∧ 0 ≤ (mat w).r ∧ 0 ≤ (mat w).s ∧
    (mat w).r ≤ (mat w).p := by
  induction w with
  | nil => decide
  | cons d w ih =>
    unfold good at h
    simp only [List.forall_mem_cons] at h
    obtain ⟨hp,hq,hr,hs,hrp⟩ := ih h.2
    have hd := h.1
    simp [mat,mul,symbol]
    exact ⟨by nlinarith,by nlinarith,hp.le,hq,by nlinarith⟩

theorem rev_good {w : List ℤ} (h : good w) : good w.reverse := by
  intro d hd
  exact h d (List.mem_reverse.mp hd)

theorem bound_q {w : List ℤ} (h : good w) : (mat w).q ≤ (mat w).p := by
  have hr := (bounds (rev_good h)).2.2.2.2
  simpa [mat_reverse,tr] using hr

theorem nonempty_cols {w : List ℤ} (h : good w) (hne : w ≠ []) :
    0 < (mat w).r ∧ (mat w).s ≤ (mat w).r := by
  cases w with
  | nil => contradiction
  | cons d w =>
    have ht : good w := by intro x hx; exact h x (by simp [hx])
    simpa [mat,mul,symbol] using And.intro (bounds ht).1 (bound_q ht)

theorem copies_step (w : List ℤ) (k : ℕ) : copies w (k+1) = w ++ copies w k := by
  simp [copies,List.replicate_succ]

theorem copies_good {w : List ℤ} (h : good w) (k : ℕ) : good (copies w k) := by
  induction k with
  | zero => simp [copies,good]
  | succ k ih => rw [copies_step]; exact app_good h ih

theorem copies_length (w : List ℤ) (k : ℕ) : (copies w k).length=k*w.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies_step,List.length_append,ih]; ring

end Center
