import Board
import Tiles
open Finset
namespace OddGrids
open scoped Classical
noncomputable section

def cut (w h r : ℤ) := grid w h \ grid r 1

theorem cutCount {w h r : ℤ} (hr : 0 ≤ r) (hw : r ≤ w) (hh : 0<h) :
    ((cut w h r).card : ℤ) = w*h-r := by
  have sub : grid r 1 ⊆ grid w h := by
    intro x
    simp only [box]
    omega
  rw [cut,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    area (by omega) (by omega),area hr (by omega),mul_one]

def before (f : Field) (p : Point) : Point :=
  if (f p.1 p.2).on then
    if (f p.1 p.2).enter then (p.1-1,p.2) else (p.1,p.2-1)
  else p

def draw (f : Field) (p : Point) : Segment :=
  ((2*(before f p).1+1,2*(before f p).2+1),(2*p.1,2*p.2))

def mirrorPt (w : ℤ) (p : Point) : Point := (2*w-1-p.1,p.2)
def reflect (w : ℤ) (e : Segment) : Segment := (mirrorPt w e.1,mirrorPt w e.2)

variable {w h r H : ℤ} {f : Field} {u : Port} {p q : Point}

theorem cutBox (e : p ∈ cut w h r) :
    (0 ≤ p.1 ∧ p.1 < w) ∧ (0 ≤ p.2 ∧ p.2 < h) ∧ (r ≤ p.1 ∨ 0 < p.2) := by
  simp only [cut,mem_sdiff,box] at e
  omega

theorem incoming (L : Lines w H f (normal r shut) u) (hh : h ≤ H) (e : p ∈ cut w h r) :
    before f p ∈ grid w h ∧
      (((before f p)=p ∧ ¬(f p.1 p.2).on) ∨
       (p=( (before f p).1+1,(before f p).2) ∧ (f (before f p).1 (before f p).2).hi) ∨
       (p=( (before f p).1,(before f p).2+1) ∧ (f (before f p).1 (before f p).2).up)) := by
  have a := cutBox e
  unfold before
  split
  · rename_i on
    split
    · rename_i q
      have hx : 0<p.1 := by
        by_contra! he
        have hx := L.left p.2 (by omega) (by omega)
        rw [← show p.1=0 by omega] at hx
        exact (hx.mp ⟨on,q⟩).2
      have b := L.row (p.1-1) p.2 (by omega) (by omega) (by omega) (by omega)
      rw [sub_add_cancel] at b
      exact ⟨box.mpr (by simp only; omega),.inr (.inl ⟨by simp,b.mpr ⟨on,q⟩⟩)⟩
    · rename_i q
      have hy : 0<p.2 := by
        by_contra! he
        have hy := L.bottom p.1 (by omega) (by omega)
        rw [← show p.2=0 by omega] at hy
        have := (hy.mp ⟨on,q⟩).1
        omega
      have b := L.col p.1 (p.2-1) (by omega) (by omega) (by omega) (by omega)
      rw [sub_add_cancel] at b
      exact ⟨box.mpr (by simp only; omega),.inr (.inr ⟨by simp,b.mpr ⟨on,q⟩⟩)⟩
  · exact ⟨box.mpr ⟨a.1,a.2.1⟩,.inl ⟨rfl,by assumption⟩⟩

theorem beforeInj (L : Lines w H f (normal r shut) u) (hh : h ≤ H)
    (e : p ∈ cut w h r) (a : q ∈ cut w h r) (b : before f p = before f q) : p=q := by
  have c := (incoming L hh e).2
  have d := (incoming L hh a).2
  rw [b] at c
  grind [Node.hi,Node.up]

theorem drawUnit (L : Lines w H f (normal r shut) u) (hh : h ≤ H)
    (e : p ∈ cut w h r) : Diagonal w h (draw f p) := by
  have b := (incoming L hh e).1
  have a := cutBox e
  simp only [Diagonal,draw,box,UnitStep,before] at b ⊢
  split_ifs at * <;> simp only [or_true,true_and] at * <;> omega

theorem reflectUnit {e : Segment} (a : Diagonal w h e) : Diagonal w h (reflect w e) := by
  simp only [Diagonal,box,UnitStep,reflect,mirrorPt] at *
  omega

theorem targetDraw {f g : Field} (b : (draw f p).2 = (draw g q).2) : p=q := by
  simp only [draw,Prod.mk.injEq] at b
  exact Prod.ext (by omega) (by omega)

theorem sourceDraw {f : Field} (b : (draw f p).1 = (draw f q).1) :
    before f p = before f q := by
  simp only [draw,Prod.mk.injEq] at b
  exact Prod.ext (by omega) (by omega)

theorem cellDraw {f : Field} (b : cell (draw f p) = cell (draw f q)) : p=q := by
  simp only [draw,cell,Prod.mk.injEq,before] at b
  split_ifs at b <;> (try simp only at b) <;> exact Prod.ext (by omega) (by omega)

end
end OddGrids
