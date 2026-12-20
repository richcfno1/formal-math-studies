import Basis

namespace Shevelev
noncomputable section
variable {R : Type*} [CommRing R]

theorem stepE (x : R) (m : ℕ) :
    E x (m+1) = (x+2*m+1)*E (x+1) m+B (x+1) m := by
  unfold E
  rw [S]
  push_cast
  rw [show x+(m+1)=x+1+m by ring,D_rev]
  ring

theorem stepB (x : R) (m : ℕ) :
    B (x+1) (m+1) = (x+1)*B (x+1+1) m := by
  rw [Nat.add_comm,B_add _ 1]
  simp [B]

theorem moveE (x : R) (m : ℕ) :
    (2*x+2*m+3)*E (x+1) (m+1) =
      2*(x+2*m+2)*E x (m+1) - (m+1)*B (x+1) m := by
  induction m generalizing x with
  | zero => simp [E,S,D,B]; ring
  | succ m ih =>
    rw [stepE _ (m+1),stepE x (m+1),stepB x,B.eq_2 (x+1+1) m]
    push_cast
    linear_combination (x+2*m+4) * ih (x+1)

theorem stepO (x : R) (m : ℕ) :
    O x (m+1) = 2*(x+2*m+2)*E x (m+1)+x*B (x+1) m := by
  rw [O,D_rev,show B x (m+1)=B x (1+m) by rw [Nat.add_comm],B_add x 1 m]
  simp [B]
  ring

theorem even_rule (x : R) (m : ℕ) :
    4*O x (m+1) =
      4*(x+(2*m+2))*E x (m+1)+2*(2*x+(2*m+2)+1)*E (x+1) (m+1)+
      (4*x+(2*m+2))*B (x+1) m := by
  rw [stepO]
  linear_combination -2 * moveE x m

theorem transition (x : R) (m : ℕ) :
    (2*x+2*m+1)*E x (m+1) = (x+2*m+1)*O x m+x*B (x+1) m := by
  cases m with
  | zero => simp [O,E,B,S,D]; ring
  | succ m =>
    rw [stepE _ (m+1),stepO,B.eq_2 _ m]
    push_cast
    linear_combination (x+2*m+3) * moveE x m

theorem odd_rule (x : R) (m : ℕ) :
    4*(2*x+(2*m+1))*E x (m+1) =
      2*(x+(2*m+1))*O x m+(2*x+(2*m+1))*O (x+1) m+
      (4*x+(2*m+1))*B (x+1) m := by
  have t : 2*E x (m+1) = O (x+1) m + B (x+1) m := by
    rw [stepE,O,D_rev]
    ring
  linear_combination 2 * transition x m + (2*x+2*m+1) * t

end
end Shevelev
