import Circular.GridNear
import Circular.GridAdjacent

namespace Grid
variable {m A h K : Nat}

private def OO (m v x y : Nat) : Prop :=
  x%6=5 ∧ y%6=3 ∧ y<6*m ∧ v=2 ∧ x=y+2

private def Dec (A x y : Nat) : Prop := (x=0 ∧ y=A-1) ∨ y+1=x

private theorem descend (A i : Nat) (ha : 0<A) : Dec A (col A i) (col A (i+1)) := by
  have := row_step i ha
  unfold Dec; omega

private theorem double {x y a b v : Nat} (ha : 6*m+2≤A) (hv : 0<v) (va : v<A)
    (dx : Dec A x a) (dy : Dec A y b)
    (off : (y+v=x ∨ y+v=x+A))
    (e : Kind m 1 v x y) (f : Kind m 1 v a b) :
    OO m v x y ∨ OO m v a b := by
  unfold Dec at *
  unfold OO
  unfold Kind at *
  omega

private theorem no_wrap {x a b : Nat} (ha : 6*m+2≤A)
    (dx : Dec A x a) (da : Dec A a b)
    (ax : x%2=0 ∨ (x<6*m ∧ 2<x%6))
    (aa : a%2=0 ∨ (a<6*m ∧ 2<a%6))
    (ab : b%2=0 ∨ (b<6*m ∧ 2<b%6)) : a+1=x ∧ b+1=a := by
  unfold Dec at *; omega

private theorem triple {d v x a c y b e : Nat} (ha : 6*m+2≤A)
    (dx : Dec A x a) (da : Dec A a c) (dy : Dec A y b) (db : Dec A b e)
    (u : Kind m d v x y) (w : Kind m d v a b) (z : Kind m d v c e) :
    OO m v a b := by
  have good {p q : Nat} (l : Kind m d v p q) :
      (p%2=0 ∨ (p<6*m ∧ 2<p%6)) ∧ (q%2=0 ∨ (q<6*m ∧ 2<q%6)) := by
    unfold Kind at l; omega
  have ax := no_wrap ha dx da (good u).1 (good w).1 (good z).1
  have by' := no_wrap ha dy db (good u).2 (good w).2 (good z).2
  clear dx da dy db good
  unfold Kind at *
  have ee : x%2=0 ∧ y%2=0 := by omega
  unfold OO
  omega

theorem off {m A h K : Nat} (g : Clock m A K) (sh : Shape m A h) (i d v : Nat)
    (hv : 0 < v) (va : v < A) (hd : d ≤ 5)
    (E : Matches g h i (A*d+v) (d+1)) : False := by
  have ha : 0<A := by omega
  have H (j : Nat) (hj : j ≤ d) := near g sh hv va hd (next_match E j (by omega))
  have fst := H 0 (by omega)
  rw [Nat.add_zero] at fst
  have snd := (H 1 (by omega)).2
  have sq : ∃ j, j≤1 ∧ (2≤d → j=1) ∧ OO m v (col A (i+j)) (col A (i+j+(A*d+v))) := by
    rw [Nat.add_right_comm i 1] at snd
    by_cases one : d=1
    · subst d
      have ho := offset i 1 v va
      rw [Nat.add_assoc i (A*1) v] at ho
      rcases double sh.low hv va (descend _ i ha) (descend _ (i+(A*1+v)) ha)
          (by omega) fst.2 snd with k | k
      · exact ⟨0,by omega,by omega,k⟩
      · exact ⟨1,by omega,by omega,by rw [Nat.add_right_comm i 1]; exact k⟩
    have trd := (H 2 (by omega)).2
    rw [Nat.add_right_comm i 2] at trd
    refine ⟨1,by omega,by omega,?_⟩
    rw [Nat.add_right_comm i 1]
    exact triple sh.low (descend _ _ ha) (descend _ _ ha)
      (descend _ _ ha) (descend _ _ ha) fst.2 snd trd
  obtain ⟨j,jj,lj,x,y,yl,rfl,xy⟩ := sq
  exact no_odd_pair g sh i d hd E jj fst.1 lj x y yl xy

end Grid
