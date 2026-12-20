import Threshold
namespace Powers
open List
variable {α : Type} {w z : List α} {β : Cut} {l r p g : ℕ}

/-- An extension by one letter at the gap following g original letters. -/
def Insertion (w z : List α) (g : ℕ) :=
  ∃ (u v : List α) (a : α), w=u++v ∧ z=u++a::v ∧ u.length=g

theorem Insertion.size (d : Insertion w z g) :
    g≤w.length ∧ z.length=w.length+1 := by
  obtain ⟨x,y,a,rfl,rfl,rfl⟩ := d
  simp [Nat.add_assoc]

theorem Insertion.left (d : Insertion w z g) {i : ℕ} (h : i<g) : z[i]?=w[i]? := by
  obtain ⟨x,y,a,rfl,rfl,rfl⟩ := d
  rw [getElem?_append_left h,getElem?_append_left h]

theorem Insertion.right (d : Insertion w z g) {i : ℕ} (h : g<i) :
    z[i]?=w[i-1]? := by
  obtain ⟨x,y,a,rfl,rfl,rfl⟩ := d
  rw [getElem?_append_right (by omega),getElem?_append_right (by omega),
    show i-x.length=i-1-x.length+1 by omega,getElem?_cons_succ]

theorem Insertion.reflect (d : Insertion w z g) :
    Insertion w.reverse z.reverse (w.length-g) := by
  obtain ⟨x,y,a,rfl,rfl,rfl⟩ := d
  exact ⟨y.reverse,x.reverse,a,by simp,by simp [append_assoc],by simp⟩

theorem Insertion.crosses (d : Insertion w z g) (f : Free β w)
    (b : Violation β z l r p) : g<r := by
  apply Nat.lt_of_not_ge
  intro h
  exact f ⟨l,r,p,b.copy (h.trans d.size.1) (fun _ u => d.left (u.trans_le h))⟩

def insertAt (w : List α) (g : ℕ) (a : α) := w.take g ++ a::w.drop g

theorem insertAt_spec (w : List α) {g : ℕ} (h : g≤w.length) (a : α) :
    Insertion w (insertAt w g a) g :=
  ⟨_,_,a,(take_append_drop g w).symm,rfl,by rw [length_take,min_eq_left h]⟩

theorem insertAt_at (w : List α) {g : ℕ} (h : g≤w.length) (a : α) :
    (insertAt w g a)[g]?=some a := by
  rw [insertAt,getElem?_append_right (by simp),length_take,min_eq_left h,Nat.sub_self,
    getElem?_cons_zero]

theorem Extremal.blocked (h : Extremal β w) (g : ℕ) (a : α) :
    Bad β (insertAt w g a) := h.2 _ _ (take_append_drop g w).symm a
end Powers
