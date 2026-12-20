import Circular.GridSlots
namespace Grid
variable {m A h K : Nat}

def col (A i : Nat) := A-1-i%A

theorem col_lt (i : Nat) (ha : 0<A) : col A i < A := by unfold col; omega

theorem shift_col (i d : Nat) : col A (i+A*d) = col A i := by
  unfold col; rw [Nat.add_mul_mod_self_left]

theorem same_row {i j : Nat} (ha : 0<A) (le : j ≤ col A i) :
    (i+j)/A = i/A ∧ col A (i+j)+j = col A i := by
  unfold col at *
  have r := Nat.mod_lt i ha
  have e : i+j = i%A+j + A*(i/A) := by have := Nat.mod_add_div i A; omega
  rw [e,Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega : i%A+j < A), Nat.mod_eq_of_lt (by omega : i%A+j < A)]
  omega

theorem row_step (i : Nat) (ha : 0<A) :
    (col A i = 0 ∧ col A (i+1) = A-1 ∧ (i+1)/A=i/A+1) ∨
    (col A (i+1)+1=col A i ∧ (i+1)/A=i/A) := by
  by_cases z : col A i = 0
  · left
    unfold col at *
    have := Nat.mod_lt i ha
    have e : i+1 = 0+A*(i/A+1) := by
      rw [Nat.mul_add,Nat.mul_one]; have := Nat.mod_add_div i A; omega
    rw [e,Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left,Nat.zero_div,Nat.zero_mod]
    omega
  · have e := same_row ha (show 1 ≤ col A i by omega)
    exact .inr ⟨e.2,e.1⟩

theorem offset (i d v : Nat) (hv : v<A) :
    ((i+A*d+v)/A=i/A+d ∧ col A (i+A*d+v)+v=col A i) ∨
    ((i+A*d+v)/A=i/A+d+1 ∧ col A (i+A*d+v)+v=col A i+A) := by
  have ha : 0<A := by omega
  by_cases z : v ≤ col A (i+A*d)
  · have e := same_row ha z
    rw [shift_col, Nat.add_mul_div_left _ _ ha] at e
    exact .inl e
  · right
    rw [shift_col] at z
    unfold col at *
    have := Nat.mod_lt i ha
    have e : i+A*d+v = (i%A+v-A)+A*(i/A+d+1) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]; have := Nat.mod_add_div i A; omega
    rw [e,Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt (by omega : i%A+v-A<A),Nat.mod_eq_of_lt (by omega : i%A+v-A<A)]
    omega

theorem two_rows {R D : Nat} (hd : D < h) :
    ((R+D)/h=R/h ∧ (R+D)%h=R%h+D) ∨
    ((R+D)/h=R/h+1 ∧ (R+D)%h+h=R%h+D) := by
  have hh : 0<h := by omega
  have := Nat.mod_lt R hh
  have e := Nat.mod_add_div R h
  by_cases lt : R%h+D < h
  · left
    rw [show R+D=R%h+D+h*(R/h) by omega,
        Nat.add_mul_div_left _ _ hh,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]; omega
  · right
    rw [show R+D=R%h+D-h+h*(R/h+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
        Nat.add_mul_div_left _ _ hh,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt (by omega : R%h+D-h<h),Nat.mod_eq_of_lt (by omega : R%h+D-h<h)]
    omega

def Matches (g : Clock m A K) (h i p l : Nat) : Prop :=
  ∀ j, j < l → word g h (i+j) = word g h (i+p+j)

theorem next_match {g : Clock m A K} {i p l : Nat} (e : Matches g h i p l)
    (j : Nat) (hj : j < l) : word g h (i+j) = word g h (i+j+p) := by
  rw [Nat.add_right_comm i j p]; exact e j hj

theorem get_color (g : Clock m A K) {i j : Nat} (ha : 0<A)
    (le : j ≤ col A i) (h : Nat) :
    word g h (i+j) = color g h (i/A/h) (i/A%h) (col A i-j) := by
  have e := same_row ha le
  change color _ _ _ _ (col A (i+j)) = _
  rw [e.1, show col A (i+j) = col A i-j by omega]

end Grid
