import Grid
open Finset
namespace OddGrids
abbrev Segment := Point × Point

def cell (e : Segment) : Point :=
  (min e.1.1 e.2.1, min e.1.2 e.2.2)

def UnitStep (x y : ℤ) : Prop := y=x+1 ∨ x=y+1

def Diagonal (w h : ℤ) (e : Segment) : Prop :=
  e.1 ∈ grid (2*w) (2*h) ∧ e.2 ∈ grid (2*w) (2*h) ∧
  UnitStep e.1.1 e.2.1 ∧ UnitStep e.1.2 e.2.2 ∧ e.1.2%2=1

structure Selection (w h : ℤ) (S : Finset Segment) : Prop where
  unit : ∀ e ∈ S, Diagonal w h e
  ends : ∀ e ∈ S, ∀ d ∈ S, e.1=d.1 ∨ e.1=d.2 ∨ e.2=d.1 ∨ e.2=d.2 → e=d
  cells : ∀ e ∈ S, ∀ d ∈ S, cell e=cell d → e=d

def block (x : Point) : Point := (x.1/2,x.2/2)
def src (e : Segment) := block e.1
def dst (e : Segment) := block e.2
def red (e : Segment) := e.1.1%2=1
instance (e : Segment) : Decidable (red e) := inferInstanceAs (Decidable (e.1.1%2=1))

theorem shrink {w h : ℤ} {x : Point} (e : x ∈ grid (2*w) (2*h)) : block x ∈ grid w h := by
  simp only [box,block] at *
  omega

theorem Diagonal.evenY {w h : ℤ} {e : Segment} (u : Diagonal w h e) : e.2.2%2=0 := by
  unfold Diagonal UnitStep at u
  omega

theorem Diagonal.ordered {w h : ℤ} {e : Segment} (u : Diagonal w h e) :
    (src e).2 ≤ (dst e).2 ∧
      (if red e then (src e).1 ≤ (dst e).1 else (dst e).1 ≤ (src e).1) := by
  simp only [Diagonal,UnitStep] at u
  simp only [src,dst,block]
  constructor
  · omega
  split <;> unfold red at * <;> omega

theorem sameSource {w h : ℤ} {e d : Segment} (ue : Diagonal w h e) (ud : Diagonal w h d)
    (eq : red e ↔ red d) (u : src e=src d) : e.1=d.1 := by
  simp only [Diagonal,red,src,block,Prod.mk.injEq] at *
  exact Prod.ext (by omega) (by omega)

theorem sameTarget {w h : ℤ} {e d : Segment} (ue : Diagonal w h e) (ud : Diagonal w h d)
    (eq : red e ↔ red d) (u : dst e=dst d) : e.2=d.2 := by
  have := ue.evenY
  have := ud.evenY
  simp only [Diagonal,UnitStep,red,dst,block,Prod.mk.injEq] at *
  exact Prod.ext (by omega) (by omega)

theorem localCell {w h : ℤ} {e : Segment} (u : Diagonal w h e) {p : Point}
    (a : src e=p) (b : dst e=p) : cell e=(2*p.1,2*p.2) := by
  simp only [Diagonal,UnitStep,dst,src,block,cell] at *
  have := congrArg Prod.fst a
  have := congrArg Prod.fst b
  have := congrArg Prod.snd a
  have := congrArg Prod.snd b
  simp only at *
  exact Prod.ext (by simp; omega) (by simp; omega)

end OddGrids
