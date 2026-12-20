import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card

namespace Grid

abbrev V (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

def X (v : V n) : ℤ := v.1.val
def Y (v : V n) : ℤ := v.2.val

def Step (x y a b : ℤ) :=
  (x=a ∧ (y+1=b ∨ y-1=b)) ∨ (y=b ∧ (x+1=a ∨ x-1=a))

def Adj (v w : V n) := Step (X v) (Y v) (X w) (Y w)

def Efficient (S : V n → Prop) :=
  (∀ x, ¬S x → ∃! y, Adj x y ∧ S y) ∧
  (∀ x, S x → ∀ y z, Adj x y → S y → Adj x z → S z → y=z)

abbrev Solution (n : ℕ) := {S : V n → Prop // Efficient S}

abbrev Auto (n : ℕ) :=
  {f : Equiv.Perm (V n) // ∀ x y, Adj (f x) (f y) ↔ Adj x y}

def Same (A B : Solution n) := ∃ f : Auto n, ∀ x, A.val x ↔ B.val (f.val x)

def classes (n : ℕ) : Setoid (Solution n) where
  r := Same
  iseqv := by
    constructor
    · intro A
      exact ⟨⟨Equiv.refl _,fun _ _ => Iff.rfl⟩,fun _ => Iff.rfl⟩
    · rintro A B ⟨f,e⟩
      have h : ∀ x y, Adj (f.val.symm x) (f.val.symm y) ↔ Adj x y := by
        intro x y
        simpa using (f.property (f.val.symm x) (f.val.symm y)).symm
      refine ⟨⟨f.val.symm,h⟩,fun x => ?_⟩
      simpa using (e (f.val.symm x)).symm
    · rintro A B C ⟨f,e⟩ ⟨g,h⟩
      exact ⟨⟨f.val.trans g.val,fun x y => (g.property _ _).trans (f.property x y)⟩,
        fun x => (e x).trans (h _)⟩

noncomputable def count (n : ℕ) := Nat.card (Quotient (classes n))

theorem orbit_bound (n : ℕ) : Nat.card (Solution n) ≤ count n * Nat.card (Auto n) := by
  let π := Quotient.mk (classes n)
  have lift (s : Solution n) : Same s (π s).out := Quotient.exact (Quotient.out_eq (π s)).symm
  choose f hf using lift
  let code (s : Solution n) : Quotient (classes n) × Auto n := (π s,f s)
  have inj : Function.Injective code := by
    intro s t e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    apply Subtype.ext
    funext x
    apply propext
    exact (hf s x).trans (by rw [p,q]; exact (hf t x).symm)
  rw [count,← Nat.card_prod]
  exact Nat.card_le_card_of_injective code inj

theorem inside (v : V n) : 0 ≤ X v ∧ X v < n ∧ 0 ≤ Y v ∧ Y v < n := by
  unfold X Y
  omega

theorem coords (v w : V n) (x : X v=X w) (y : Y v=Y w) : v=w := by
  unfold X at x
  unfold Y at y
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem vertex {a b : ℤ} (x : 0 ≤ a ∧ a < n) (y : 0 ≤ b ∧ b < n) :
    ∃ w : V n, X w=a ∧ Y w=b := by
  exact ⟨(⟨a.toNat,by omega⟩,⟨b.toNat,by omega⟩),by simp [X,x.1],by simp [Y,y.1]⟩

end Grid
