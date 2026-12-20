import Tail
namespace CF
noncomputable section

theorem pair_window {M A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hm : 1 < M) (hu : M * B ≤ A) (hv : M * D ≤ C) :
    (M-2)*(A*C) ≤ M*((A-B)*(C-D)) ∧ (A-B)*(C-D) ≤ A*C := by
  have hp : 0 < M := by linarith
  constructor
  · linear_combination C*hu + A*hv + M*(mul_nonneg hb hd)
  · have ad : 0 ≤ C-D := by nlinarith
    nlinarith [mul_nonneg hb ad,mul_nonneg ha hd]

theorem raw_window {x : ℝ} (hx : ShiftRange x) (n : ℕ) (hn : 4 ≤ n) :
    (((2*(n:ℝ)+1)*(2*n+5)+3)*B x (n+1)^2 ≤
      ((2*(n:ℝ)+1)*(2*n+5))*(B x n*B x (n+2))) ∧
    ((2*(n:ℝ))*(2*n+6)*(B x n*B x (n+2)) ≤
      ((2*(n:ℝ))*(2*n+6)+9)*B x (n+1)^2) := by
  have h := barriers hx n hn
  have q := barriers hx (n+1) (by omega)
  have p := h.pos
  have t := q.pos
  have g := q.lo
  have j := q.hi
  push_cast at g j
  constructor
  · linear_combination (2*(n:ℝ)+2)*B x (n+1)*h.hi + (2*(n:ℝ)+1)*B x n*g
  · linear_combination (2*(n:ℝ)+3)*B x (n+1)*h.lo + (2*(n:ℝ))*B x n*j

theorem transfer {t P Q U V : ℝ} (ht : 36 ≤ t)
    (hp : 0 < P) (hlo : ((2*t+1)*(2*t+5)+3)*P ≤ ((2*t+1)*(2*t+5))*Q)
    (hhi : (2*t)*(2*t+6)*Q ≤ ((2*t)*(2*t+6)+9)*P)
    (hu : (5*t^2-2)*P ≤ 5*t^2*U) (hv : (5*t^2-2)*Q ≤ 5*t^2*V)
    (hu' : U ≤ P) (hv' : V ≤ Q) :
    (4*t^2+1)*U < 4*t^2*V ∧ t^2*V < (t^2+3)*U := by
  have tp : 0 < t := by linarith
  have t2 : 0 < 5*t^2-2 := by nlinarith
  constructor
  · have res : 0 < 8*t^2-156*t-89 := by nlinarith
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5*((2*t+1)*(2*t+5)) by positivity)
    linear_combination 4*(5*t^2-2)*hlo + 4*((2*t+1)*(2*t+5))*hv +
      5*((2*t+1)*(2*t+5))*(4*t^2+1)*hu' + P*res
  · have res : 0 < 7*t^4+156*t^3-24*t^2-72*t := by
      have h : 0 < 7*t^3+156*t^2-24*t-72 := by
        nlinarith [show 0 < t^3 by positivity]
      nlinarith [mul_pos tp h]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5*t^2*(2*t)*(2*t+6) by positivity)
    linear_combination 5*t^4*hhi + (2*t)*(2*t+6)*(t^2+3)*hu +
      5*t^4*(2*t)*(2*t+6)*hv' + P*res

def D (x y : ℝ) (n : ℕ) := B x n - B y n

theorem window {x y : ℝ} (hx : ShiftRange x) (hy : SmallRange y) (n : ℕ) (hn : 36 ≤ n) :
    (4*(n:ℝ)^2+1)*D x y (n+1)^2 < 4*n^2*(D x y n*D x y (n+2)) ∧
    (n:ℝ)^2*(D x y n*D x y (n+2)) < ((n:ℝ)^2+3)*D x y (n+1)^2 := by
  have ht : 36 ≤ (n:ℝ) := by exact_mod_cast hn
  have m : 1 < 5*(n:ℝ)^2 := by nlinarith
  have a0 := (barriers hx n (by omega)).pos
  have a1 := (barriers hx (n+1) (by omega)).pos
  have a2 := (barriers hx (n+2) (by omega)).pos
  have b0 := remainder hx hy n n hn le_rfl
  have b1 := remainder hx hy n (n+1) hn (by omega)
  have b2 := remainder hx hy n (n+2) hn (by omega)
  have u := pair_window a1.le b1.1 a1.le b1.1 m b1.2 b1.2
  have v := pair_window a0.le b0.1 a2.le b2.1 m b0.2 b2.2
  have w := raw_window hx n (by omega)
  unfold D
  simpa only [pow_two] using transfer ht (mul_pos a1 a1)
    (by simpa only [pow_two] using w.1) (by simpa only [pow_two] using w.2)
    u.1 v.1 u.2 v.2

end
end CF
