import Draw
namespace OddGrids
open scoped Classical

variable {w h r s H : ℤ} {f g : Field} {u v : Port} {p q : Point}

def free (e : Segment) := (cell e).1%2=0 ∨ (cell e).2%2=0

theorem freeDraw (f : Field) (p : Point) : free (draw f p) := by
  simp only [free,cell,draw,before]
  split_ifs <;> (try simp only) <;> omega

theorem freeReflect {e : Segment} (b : free e) (a : Diagonal w h e) : free (reflect w e) := by
  simp only [free,cell,reflect,mirrorPt,Diagonal,UnitStep] at *
  omega

theorem crossed {w : ℤ} {e d : Segment} :
    (reflect w e).1 = (reflect w d).1 ↔ e.1=d.1 := by
  simp only [reflect,mirrorPt,Prod.mk.injEq]
  constructor
  · rintro ⟨h,h'⟩; exact Prod.ext (by omega) h'
  · grind

theorem unreflect {w : ℤ} {e d : Segment} :
    (reflect w e).2 = (reflect w d).2 ↔ e.2=d.2 := by
  simp only [reflect,mirrorPt,Prod.mk.injEq]
  constructor
  · rintro ⟨h,h'⟩; exact Prod.ext (by omega) h'
  · grind

theorem sameSquare {e d : Segment} (a : Diagonal w h e) (b : Diagonal w h d)
    (q : cell (reflect w e) = cell (reflect w d)) : cell e = cell d := by
  simp only [Diagonal,UnitStep,cell,reflect,mirrorPt,Prod.mk.injEq] at *
  omega

def occ (f : Field) (p : Point) := f p.1 p.2

theorem interference (a : cell (draw f p) = cell (reflect w (draw g q))) :
    p.2=q.2 ∧
      ((w-1-p.1=q.1 ∧
        ((¬(occ f p).on ∧ ¬(occ g q).on) ∨ ((occ f p).dn ∧ (occ g q).dn))) ∨
       (w-p.1=q.1 ∧ (occ f p).ho ∧ (occ g q).ho)) := by
  simp only [draw,before,cell,reflect,mirrorPt,Prod.mk.injEq] at a
  simp only [occ,Node.ho,Node.dn]
  split_ifs at a <;> (try simp only at a) <;> grind

theorem disjointCells (W : Weave w H (normal r shut) (normal s shut) u v f g)
    (hh : h ≤ H) (ep : p ∈ cut w h r) (eq : q ∈ cut w h s) :
    cell (draw f p) ≠ cell (reflect w (draw g q)) := by
  intro bad
  have b := cutBox ep
  have c := cutBox eq
  obtain ⟨y,⟨x,z⟩|⟨x,z,t⟩⟩ := interference bad
  · have l := W.valid p.1 p.2 (by omega) (by omega) (by omega) (by omega)
    rw [x] at l
    unfold occ at z
    rw [← y] at z
    exact z.elim (fun u => l.1.elim u.1 u.2) l.2.2.2.1
  · have l := W.valid (p.1-1) p.2 (by omega) (by omega) (by omega) (by omega)
    rw [show w-1-(p.1-1)=q.1 by omega] at l
    have i := W.red.row (p.1-1) p.2 (by omega) (by omega) (by omega) (by omega)
    rw [sub_add_cancel] at i
    unfold occ at t
    rw [← y] at t
    exact l.2.1 ⟨i.mpr z,t⟩

end OddGrids
