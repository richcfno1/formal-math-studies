import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card

noncomputable section
namespace Para
open Finset
abbrev Relation := ℕ → ℕ → Prop

def Free (r : ℕ → ℕ) (i v : ℕ) := ∀ j, j < i → r j ≠ v

def Rich (R : Relation) := ∀ x k : ℕ, ∃ y, k < y ∧ R x y

/-- The riffle lists the center, then alternately the next left and right entry. -/
structure Run (R : Relation) (r : ℕ → ℕ) : Prop where
  start : r 0 = 1
  pos (i : ℕ) : 0 < r i
  injective : Function.Injective r
  edge {i : ℕ} : 0 < i → R (r (i-2)) (r i)
  least {i v : ℕ} : 0 < i → 0 < v → R (r (i-2)) v → Free r i v → r i ≤ v

def Admissible (R : Relation) (n : ℕ) (u : ℕ → ℕ) (y : ℕ) :=
  0 < y ∧ R (u (n+1-2)) y ∧ Free u (n+1) y

theorem Rich.available {R : Relation} (h : Rich R) (n : ℕ) (u : ℕ → ℕ) :
    ∃ y, Admissible R n u y := by
  obtain ⟨y,hy,he⟩ := h (u (n+1-2)) (∑ i ∈ range (n+1), u i)
  refine ⟨y,by omega,he,fun i hi => ?_⟩
  have hh := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  omega

def chooseNext {R : Relation} (h : Rich R) (n : ℕ) (u : ℕ → ℕ) : ℕ := by
  classical
  exact Nat.find (h.available n u)

def riffle {R : Relation} (h : Rich R) : ℕ → ℕ
  | 0 => 1
  | n+1 => chooseNext h n (fun i => if _ : i < n+1 then riffle h i else 0)
termination_by n => n

variable {R : Relation} {r s : ℕ → ℕ}

theorem riffle_spec (h : Rich R) (n : ℕ) :
    Admissible R n (riffle h) (riffle h (n+1)) ∧
    ∀ y, Admissible R n (riffle h) y → riffle h (n+1) ≤ y := by
  classical
  let u (i : ℕ) := if i < n+1 then riffle h i else 0
  have e (i : ℕ) (hi : i < n+1) : u i = riffle h i := ite_eq_left hi
  have he (y : ℕ) : Admissible R n (riffle h) y ↔ Admissible R n u y := by
    unfold Admissible Free
    rw [e _ (by omega : n+1-2 < n+1)]
    simp only [and_congr_right_iff]
    intro _ _
    exact forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
  have er : riffle h (n+1) = chooseNext h n u := by
    rw [riffle]
    simp [u]
  rw [er,he]
  exact ⟨Nat.find_spec (h.available n u),fun y hy => Nat.find_min' _ ((he y).mp hy)⟩

theorem canonical (h : Rich R) : Run R (riffle h) := by
  have f {i j : ℕ} (e : i < j) : riffle h i ≠ riffle h j := by
    cases j with
    | zero => omega
    | succ j => exact (riffle_spec h j).1.2.2 i e
  constructor
  · rw [riffle]
  · intro i
    cases i with
    | zero => rw [riffle];decide
    | succ n => exact (riffle_spec h n).1.1
  · intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (f h he).elim
    · exact h
    · exact (f h he.symm).elim
  · rintro (_|n) hi
    · contradiction
    · exact (riffle_spec h n).1.2.1
  · rintro (_|n) v hi hv he hf
    · contradiction
    · exact (riffle_spec h n).2 v ⟨hv,he,hf⟩

theorem Run.best (hr : Run R r) (hs : Run R s) {i : ℕ}
    (h : ∀ j < i, r j = s j) : r i ≤ s i := by
  by_cases hi : i=0
  · simp [hi,hr.start,hs.start]
  apply hr.least (by omega) (hs.pos i)
  · rw [h _ (by omega : i-2 < i)]
    exact hs.edge (by omega)
  · intro j hj
    rw [h j hj]
    exact fun e => (Nat.ne_of_lt hj) (hs.injective e)

theorem unique (hr : Run R r) (hs : Run R s) : r=s := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih => exact le_antisymm (hr.best hs ih) (hs.best hr (fun j hj => (ih j hj).symm))

theorem well_defined (h : Rich R) : ∃! r, Run R r :=
  ⟨riffle h,canonical h,fun _ hr => unique hr (canonical h)⟩

def left (r : ℕ → ℕ) (k : ℕ) := r (2*k-1)
def right (r : ℕ → ℕ) (k : ℕ) := r (2*k)

theorem Run.grow (h : Run R r) (k : ℕ) :
    R (left r k) (left r (k+1)) ∧ R (right r k) (right r (k+1)) := by
  unfold left right
  constructor
  · simpa only [show 2*(k+1)-1-2=2*k-1 by omega] using h.edge (by omega : 0 < 2*(k+1)-1)
  · simpa only [show 2*(k+1)-2=2*k by omega] using h.edge (by omega : 0 < 2*(k+1))

end Para
