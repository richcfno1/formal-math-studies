import Intermediate.PairIndex

namespace Variable

/-- Divide cyclically ordered labels into eight intervals. The six units
of possible drift hit at most four relative classes. -/
theorem sector {n x y d t : Nat} (hn : 24 ≤ n) (ht : t ≤ 6)
    (eq : (x+3)%n=(y+d+t)%n) :
    ∃ u : Nat, u < 4 ∧ (8*x/n+1)%8 = (8*y/n+8*d/n+u)%8 := by
  have h0 : 0<n := by omega
  let p := (x+3)/n
  let q := (y+d+t)/n
  let X := 8*x/n+1+8*q
  let Y := 8*y/n+8*d/n+8*p
  have cross : x+3+n*q=y+d+t+n*p := by
    have l := Nat.div_add_mod (x+3) n
    have r := Nat.div_add_mod (y+d+t) n
    unfold p q
    omega
  have times := congrArg (fun z => 8*z) cross
  simp only [Nat.mul_add] at times
  have mux : n*X=n*(8*x/n)+n+n*(8*q) := by unfold X; rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have muy : n*Y=n*(8*y/n)+n*(8*d/n)+n*(8*p) := by unfold Y; rw [Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_left_comm n 8 q] at mux
  rw [Nat.mul_left_comm n 8 p] at muy
  have hx := Nat.div_add_mod (8*x) n
  have hy := Nat.div_add_mod (8*y) n
  have hd := Nat.div_add_mod (8*d) n
  have hx' := Nat.mod_lt (8*x) h0
  have hy' := Nat.mod_lt (8*y) h0
  have hd' := Nat.mod_lt (8*d) h0
  have ly : Y ≤ X := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a:=n) (by rw [Nat.mul_succ n X]; omega))
  have ux : X < Y+4 := Nat.lt_of_mul_lt_mul_left (a:=n) (by rw [Nat.mul_add n Y]; omega)
  refine ⟨X-Y,by omega,?_⟩
  have e : X%8=(Y+(X-Y))%8 := by rw [Nat.add_sub_of_le ly]
  rw [show X=8*x/n+1+8*q from rfl,Nat.add_mul_mod_self_left,
      show Y+(X-Y)=8*y/n+8*d/n+(X-Y)+8*p by unfold Y; omega,Nat.add_mul_mod_self_left] at e
  exact e

theorem strip_preserves {width : Nat} {i b c : Nat}
    (hit : (blow width b (width.log2+1)).testBit i = true)
    (sub : ∀ j, b.testBit j = true → c.testBit j = true) :
    (blow width c (width.log2+1)).testBit i = true := by
  generalize width.log2+1 = n at *
  induction n generalizing i with
  | zero =>
    simp only [blow,Nat.testBit_and,Bool.and_eq_true] at hit ⊢
    exact ⟨sub _ hit.1,hit.2⟩
  | succ n ih =>
    simp only [blow,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true] at hit ⊢
    rcases hit with hi | ⟨a,b⟩
    · exact Or.inl (ih hi)
    · exact Or.inr ⟨a,ih b⟩

end Variable
