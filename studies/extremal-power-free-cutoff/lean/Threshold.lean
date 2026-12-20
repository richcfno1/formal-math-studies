import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace Powers

/-- An ordinary real threshold b, or the adjacent value b⁺. -/
structure Cut where
  value : ℝ
  plus : Bool

def AtLeast (β α : Cut) :=
  α.value < β.value ∨ (α.value=β.value ∧ (α.plus=false ∨ β.plus=true))

def Reject (β : Cut) (x : ℝ) :=
  if β.plus then β.value < x else β.value ≤ x

variable {α : Type} {w z : List α} {β : Cut} {l r p : ℕ}

/-- Periodicity in the half-open interval [l,r). All real instances of the
predicate below have 0 < p and l < r ≤ w.length. -/
def Period (w : List α) (l r p : ℕ) : Prop :=
  ∀ i, l≤i → i+p<r → w[i]?=w[i+p]?

structure Violation (β : Cut) (w : List α) (l r p : ℕ) : Prop where
  active : l<r
  inside : r≤w.length
  pos : 0<p
  periodic : Period w l r p
  least : ∀ q, 0<q → Period w l r q → p≤q
  rejects : Reject β ((↑(r-l) : ℝ) / (p : ℝ))

def Bad (β : Cut) (w : List α) := ∃ l r p : ℕ, Violation β w l r p

def Free (β : Cut) (w : List α) := ¬Bad β w

def Extremal (β : Cut) (w : List α) :=
  Free β w ∧ ∀ (x y : List α), w=x++y → ∀ a, Bad β (x++a::y)

def Upper (n : ℕ) (a : Cut) :=
  ∀ β : Cut, AtLeast β a → ∀ w : List (Fin n), ¬Extremal β w

def Conjecture5 := ∃ a : Cut, Upper 2 a

def Conjecture26 := ∀ n : ℕ, 2≤n → ∃ a : Cut, Upper n a

theorem Violation.long {m : ℕ} (h : Violation β w l r p) (c : (m : ℝ)≤β.value) :
    l+m*p≤r := by
  have b : β.value≤ (↑(r-l) : ℝ) / (p : ℝ) := by
    have t := h.rejects
    unfold Reject at t
    split at t
    · exact t.le
    · exact t
  have g : (0 : ℝ)<(p : ℝ) := by exact_mod_cast h.pos
  have e := (le_div_iff₀ g).mp (c.trans b)
  have f : m*p≤r-l := by exact_mod_cast e
  have := h.active
  omega

theorem Period.copy (h : Period w l r p) (u : ∀ i<r, w[i]?=z[i]?) :
    Period z l r p := by
  intro i a b
  rw [←u i (by omega),←u _ b]
  exact h i a b

theorem Violation.copy (h : Violation β w l r p) (v : r≤z.length)
    (u : ∀ i<r, w[i]?=z[i]?) : Violation β z l r p :=
  ⟨h.active,v,h.pos,h.periodic.copy u,
    fun q t g => h.least q t (g.copy (fun i l => (u i l).symm)),h.rejects⟩

open List

theorem Period.reflect (h : Period w l r p) (v : r≤w.length) :
    Period w.reverse (w.length-r) (w.length-l) p := by
  intro i a b
  rw [getElem?_reverse (by omega),getElem?_reverse (by omega)]
  have g := h (w.length-1-(i+p)) (by omega) (by omega)
  rw [show w.length-1-(i+p)+p=w.length-1-i by omega] at g
  exact g.symm

theorem Violation.reflect (h : Violation β w l r p) :
    Violation β w.reverse (w.length-r) (w.length-l) p := by
  have v := h.inside
  have b := h.active
  refine ⟨by omega,by rw [length_reverse];omega,h.pos,h.periodic.reflect v,?_,?_⟩
  · intro q u f
    have g := f.reflect (by rw [length_reverse];omega)
    rw [reverse_reverse,length_reverse,Nat.sub_sub_self (by omega),
      Nat.sub_sub_self (by omega)] at g
    exact h.least q u g
  · rw [show w.length-l-(w.length-r)=r-l by omega]
    exact h.rejects

theorem Free.reflect (h : Free β w) : Free β w.reverse := by
  rintro ⟨l,r,p,b⟩
  have t := b.reflect
  rw [reverse_reverse] at t
  exact h ⟨_,_,_,t⟩
end Powers
