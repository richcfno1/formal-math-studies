import Sums
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace SQ
open Finset

def pair (p d i : ℕ) := f (p*i+d)+f (p*(i+1)+d)

theorem pair_abs (p d i : ℕ) : |pair p d i| ≤ 2 := by
  exact (abs_add_le ..).trans (by rw [f_abs,f_abs];norm_num)

theorem vanish {k p a : ℕ} (hc : cut k p (a%3^k) = 1) (i : ℕ) :
    f (3^k*i+a) + f (3^k*i+a+p) = 0 := by
  have e := certified hc (i+a/3^k)
  rw [mul_add,add_assoc,Nat.div_add_mod] at e
  unfold f sgn
  cases h : t (3^k*i+a) <;> cases g : t (3^k*i+a+p) <;> simp_all

theorem pair_sum {p k B : ℕ} {U : ℝ}
    (h : ∀ a, |∑ i ∈ range B, f (2^k*p*i+a)| ≤ U) (d j : ℕ) :
    |∑ i ∈ range B, pair p d (3^k*i+j)| ≤ 2*U*(1-(cut k p ((p*j+d)%3^k):ℝ)) := by
  have he (i : ℕ) : pair p d (3^k*i+j) =
      f (3^k*(p*i)+(p*j+d)) + f (3^k*(p*i)+(p*j+d)+p) := by
    rw [pair,show p*(3^k*i+j)+d = 3^k*(p*i)+(p*j+d) by ring,
      show p*(3^k*i+j+1)+d = 3^k*(p*i)+(p*j+d)+p by ring]
  simp only [he]
  by_cases hc : cut k p ((p*j+d)%3^k) = 1
  · simp only [vanish hc]
    simp [hc]
  · have h0 : cut k p ((p*j+d)%3^k) = 0 := by unfold cut at *;split at hc <;> simp_all
    simp only [h0,Nat.cast_zero,sub_zero,mul_one,sum_add_distrib,
      add_assoc (3^k*(p*_)) (p*j+d)]
    refine (abs_add_le ..).trans ?_
    rw [sum_ancestral,sum_ancestral,two_mul]
    exact add_le_add (h _) (h _)

theorem thin {k p : ℕ} (hp : Nat.Coprime 3 p)
    (h : 3^k ≤ 40 * ∑ j ∈ range (3^k), cut k p j) (d : ℕ) :
    ∑ j ∈ range (3^k), (1-(cut k p ((p*j+d)%3^k):ℝ)) ≤ 39/40 * (3:ℝ)^k := by
  rw [sum_sub_distrib,permute (hp.pow_left k) (Nat.pow_pos (by decide)) d
    (fun j => (cut k p j:ℝ))]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  have h' : (3:ℝ)^k ≤ 40 * ∑ j ∈ range (3^k), (cut k p j:ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast h
  linarith

theorem contract {b : ℝ} (hb : 0 ≤ b) (h : Bound b) : Bound (39/40*b) := by
  intro p hp
  obtain ⟨k,hk⟩ := many_cuts hp
  have hc : Nat.Coprime 3 (2^k*p) :=
    ((show Nat.Coprime 3 2 by decide).pow_right k).mul_right hp
  obtain ⟨C,hC,H⟩ := h _ hc
  refine ⟨3^k*C+3^k+1,by positivity,fun d N => ?_⟩
  have ht (B : ℕ) :
      |∑ i ∈ range (3^k*B), pair p d i| ≤ 2*(39/40*b)*↑(3^k*B)+2*(3:ℝ)^k*C := by
    rw [tile]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ =>
      pair_sum (fun a => H a B) d j).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (thin hp hk d) (by positivity : 0 ≤ 2*(b*B+C))).trans ?_
    push_cast
    nlinarith only [show 0 ≤ (3:ℝ)^k*C by positivity]
  have he := extend (M:=3^k) (K:=2) (Nat.pow_pos (by decide))
    (by positivity : 0 ≤ 2*(39/40*b)) (by norm_num) (pair_abs p d) ht N
  have ha := adjacent (fun i => f (p*i+d)) (fun _ => (f_abs _).le) N
  unfold pair at he
  push_cast at he
  linarith

theorem power_bound (r : ℕ) : Bound ((39/40)^r) := by
  induction r with
  | zero => simpa using bound_one
  | succ r ih =>
    rw [pow_succ']
    exact contract (by positivity) ih

theorem shrink_bound (r : ℕ) : (40+r:ℝ)*(39/40)^r ≤ 40 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [show 0 ≤ (r:ℝ)*(39/40)^r by positivity,
      show 0 ≤ (39/40:ℝ)^r by positivity]

theorem cancellation (ε : ℝ) (he : 0 < ε) (p : ℕ) (hp : Nat.Coprime 3 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d N : ℕ, |∑ i ∈ range N, f (p*i+d)| ≤ ε*N+C := by
  obtain ⟨r,hr⟩ := exists_nat_gt (40/ε)
  have e := (div_lt_iff₀ he).mp hr
  have h : (39/40:ℝ)^r ≤ ε :=
    le_of_mul_le_mul_left (by linarith [shrink_bound r] :
      ((40:ℝ)+r)*(39/40)^r ≤ (40+r)*ε) (by positivity)
  obtain ⟨C,c,g⟩ := power_bound r p hp
  exact ⟨C,c,fun d N => (g d N).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)) _)⟩

end SQ
