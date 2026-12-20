import RootTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Derivative

namespace Shevelev
noncomputable section
open Polynomial

def G (m : ℕ) := S (X:ℚ[X]) X m

theorem nextG (m : ℕ) :
    G (m+2)=2*X*D X m+(X+(m:ℚ[X])+1)*(X+(m:ℚ[X]))*G m := by
  unfold G
  rw [S.eq_2 _ _ (m+1),S.eq_2 _ _ m,D.eq_2 _ m]
  push_cast
  ring

theorem zeros (k : ℕ) : eval (0:ℚ) (G (2*k))=0 := by
  cases k with
  | zero => simp [G,S]
  | succ k =>
    rw [show 2*(k+1)=2*k+1+1 by omega,G]
    change evalRingHom (0:ℚ) (S X X (2*k+1+1)) = _
    rw [map_S]
    simp [S_zero]

theorem slope_step (k : ℕ) :
    eval (0:ℚ) (derivative (G (2*(k+1+1)))) =
    2*↑((2*(k+1)).factorial) + (↑(2*(k+1):ℕ)+1)*↑(2*(k+1):ℕ)*
      eval (0:ℚ) (derivative (G (2*(k+1)))) := by
  let m := 2*(k+1)
  have h : eval (0:ℚ) (D X m) = ↑(m.factorial) := by
    change evalRingHom (0:ℚ) (D X m) = _
    rw [map_D,show evalRingHom (0:ℚ) X=0 by simp,D_zero,
      (show Even m from ⟨k+1,by unfold m;omega⟩).neg_one_pow,one_mul]
  rw [show 2*(k+1+1)=m+2 by unfold m;omega,nextG,map_add,
    derivative_mul,derivative_mul (g:=G m),eval_add,eval_add,eval_add]
  have z : eval (0:ℚ) (G m) = 0 := zeros _
  simp only [eval_mul,z,mul_zero,zero_add,derivative_mul,derivative_X,
    derivative_ofNat,eval_ofNat,eval_X,eval_add,eval_natCast,eval_one,
    zero_mul,add_zero,mul_one,h]
  rfl

theorem growth (k : ℕ) :
    0 < eval (0:ℚ) (derivative (G (2*(k+1)))) := by
  induction k with
  | zero => norm_num [G,S,D,derivative_mul]
  | succ k ih => rw [slope_step]; positivity

theorem sum_slope (k : ℕ) :
    eval (0:ℚ) (derivative (G (2*(k+1)))) =
      2*↑((2*k+1).factorial) * ∑ i ∈ Finset.range (k+1), 1/(2*(i:ℚ)+1) := by
  induction k with
  | zero => norm_num [G,S,D,derivative_mul]
  | succ k ih =>
    rw [slope_step,ih,Finset.sum_range_succ _ (k+1),Nat.factorial_succ (2*(k+1)),
      show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ (2*k+1)]
    push_cast
    field_simp
    ring

theorem identify (f : ℕ → ℚ[X]) (h : Source f) (m : ℕ) :
    f (2*(m+1)) = (G (m+1)).comp (X+((m+1:ℕ):ℚ[X])) := by
  have t := determine h (baseChange (Int.castRingHom ℚ)) (2*m+1)
  rw [show 2*m+1+1=2*(m+1) by omega,even_eq] at t
  rw [t]
  change mapRingHom (Int.castRingHom ℚ) (E X (m+1)) =
    compRingHom (X+((m+1:ℕ):ℚ[X])) (G (m+1))
  unfold E G
  rw [map_S,map_add,map_natCast,map_S]
  simp

theorem simple (f : ℕ → ℚ[X]) (h : Source f) (n : ℕ) (hn : 0<n) (x : ℚ)
    (e : eval x (f n) = 0) : 0 < eval x (derivative (f n)) := by
  rw [classification f h n hn,RationalZeros] at e
  rcases e with ⟨rfl,_⟩|⟨⟨k,rfl⟩,rfl⟩
  · have t := determine h (baseChange (Int.castRingHom ℚ)) 2
    rw [t]
    norm_num [P,O,E,S,D,derivative_mul]
  · cases k with
    | zero => omega
    | succ k =>
      rw [show 4*(k+1)=2*(2*k+1+1) by omega,identify f h,derivative_comp]
      have g : eval (-(↑(2*(2*k+1+1):ℕ):ℚ)/2) (X+((2*k+1+1:ℕ):ℚ[X]))=0 := by
        simp
        ring
      rw [eval_mul,eval_comp,g]
      simp only [map_add,derivative_X,derivative_natCast,add_zero,eval_one,one_mul]
      rw [show 2*k+1+1=2*(k+1) by omega]
      exact growth k

theorem slope (f : ℕ → ℚ[X]) (h : Source f) (k : ℕ) :
    eval (-(2*((k:ℚ)+1))) (derivative (f (4*(k+1)))) =
      2*↑((2*k+1).factorial) * ∑ i ∈ Finset.range (k+1), 1/(2*(i:ℚ)+1) := by
  rw [show 4*(k+1)=2*(2*k+1+1) by omega,identify f h,derivative_comp,
    eval_mul,eval_comp]
  have z : eval (-(2*((k:ℚ)+1))) (X+((2*k+1+1:ℕ):ℚ[X]))=0 := by
    simp
    ring
  rw [z]
  simp only [map_add,derivative_X,derivative_natCast,add_zero,eval_one,one_mul]
  rw [show 2*k+1+1=2*(k+1) by omega]
  exact sum_slope k

end
end Shevelev
