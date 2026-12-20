import Recut
namespace Tangrams

variable {m q r s k h : ℕ}

/-- The two summands of the cut budget each use at most half of 2^m. -/
theorem budget_estimate (Q : q ≤ m + r) (H : q ≤ 2^s)
    (R : s*2^(r+1) + r + 3 ≤ m) :
    budget q (2^q) (2^(r+1)) ≤ 2^m := by
  let b := 2^(r+1)
  have pos : 0 < b := Nat.two_pow_pos _
  have M : 2^(m-1) * 2 = 2^m := by
    rw [← Nat.pow_succ, show (m-1).succ = m by omega]
  have A : 2^q / b ≤ 2^(m-1) := by
    refine Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans ?_) pos
    dsimp [b]
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have B : q^b + 1 ≤ 2^(s*b+1) := by
    have v := Nat.pow_le_pow_left H b
    rw [← Nat.pow_mul] at v
    have z := Nat.two_pow_pos (s*b)
    rw [Nat.pow_succ]
    omega
  have D : (q^b+1)*b ≤ 2^(m-1) := by
    refine (Nat.mul_le_mul_right b B).trans ?_
    dsimp [b]
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change 2^q / b + (q^b+1)*b ≤ _
  omega

theorem gap_test (K : 2^m ≤ k) (U : m < 2^(h+1))
    (room : (h+2)*2^(r+2) ≤ m) (a : Admits q k) : m+r < q := by
  have G : r+3 ≤ (h+2)*2^(r+1) := by
    have x := Nat.lt_two_pow_self (n:=r+1)
    have z := Nat.mul_le_mul_right (2^(r+1)) (show 2 ≤ h+2 by omega)
    omega
  rw [Nat.pow_succ _ (r+1),←Nat.mul_assoc] at room
  by_contra! Q
  have H : q ≤ 2^(h+2) := by
    rw [Nat.pow_succ _ (h+1)]
    omega
  have R : (h+2)*2^(r+1) + r + 3 ≤ m := by omega
  exact obstruction (Nat.two_pow_pos (r+1)) ((budget_estimate Q H R).trans
    (K.trans (Nat.le_succ _))) a

theorem height (high : 2*r+8 ≤ h) : (h+2)*2^(r+2) ≤ 2^h := by
  induction h, high using Nat.le_induction with
  | base =>
    have a := Nat.lt_two_pow_self (n:=r+3)
    have e : 2*r+8 = (r+3)+3+(r+2) := by omega
    rw [e,Nat.pow_add _ _ (r+2)]
    apply Nat.mul_le_mul_right
    rw [Nat.pow_add _ _ 3]
    omega
  | succ h ih H =>
    rw [Nat.pow_succ 2 h]
    have t := Nat.mul_le_mul_right (2^(r+2)) (show h+1+2 ≤ h+2+(h+2) by omega)
    rw [Nat.add_mul (h+2)] at t
    omega

theorem coarse_bound (K : 2^m ≤ k) (U : m < 2^(h+1)) (V : 2^h ≤ m)
    (high : 2*r+8 ≤ h) (a : Admits q k) : m+r < q :=
  gap_test K U ((height high).trans V) a

theorem fine_bound (K : 2^m ≤ k) (U : m < 2^(h+1)) (V : 2^h ≤ m)
    (high : 8 ≤ h) (a : Admits q k) :
    m+h < q + Nat.log2 (h+2) + 3 := by
  let u := Nat.log2 (h+2)
  by_cases d : u+3 ≤ h
  · have room : (h+2)*2^(h-(u+3)+2) ≤ m := by
      have x : h+2 < 2^(u+1) := Nat.lt_log2_self
      refine (Nat.mul_le_mul_right _ x.le).trans ?_
      rw [← Nat.pow_add,show u+1+(h-(u+3)+2) = h by omega]
      exact V
    have t := gap_test K U room a
    omega
  · have t := coarse_bound (r:=0) K U V high a
    omega

end Tangrams
