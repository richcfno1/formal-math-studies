import Mismatch

noncomputable section
namespace SQ
open Finset

theorem abs_sum {H : ℕ → ℝ} {b : ℝ} (h : ∀ i, |H i| ≤ b) (N : ℕ) :
    |∑ i ∈ range N, H i| ≤ b*N := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh : ∑ i ∈ range N, |H i| ≤ ∑ _ ∈ range N, b := sum_le_sum fun i _ => h i
  simpa [mul_comm] using hh

theorem tile (M B : ℕ) (H : ℕ → ℝ) :
    ∑ i ∈ range (M*B), H i = ∑ j ∈ range M, ∑ i ∈ range B, H (M*i+j) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]

theorem extend {H : ℕ → ℝ} {b C K : ℝ} {M : ℕ} (hm : 0 < M) (hb : 0 ≤ b)
    (hk : 0 ≤ K) (ht : ∀ i, |H i| ≤ K)
    (h : ∀ B : ℕ, |∑ i ∈ range (M*B), H i| ≤ b*↑(M*B)+C) (N : ℕ) :
    |∑ i ∈ range N, H i| ≤ b*N+C+K*M := by
  let B := N/M
  let r := N%M
  have e : N = M*B+r := (Nat.div_add_mod N M).symm
  have hr : (r:ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt N hm).le
  rw [e,sum_range_add]
  refine (abs_add_le ..).trans ?_
  have u := abs_sum (H:=fun i => H (M*B+i)) (fun i => ht _) r
  have v := h B
  have w : 0 ≤ b * (r:ℝ) := by positivity
  push_cast at v ⊢
  nlinarith only [v,u,mul_le_mul_of_nonneg_left hr hk,w]

theorem adjacent (H : ℕ → ℝ) (h : ∀ i, |H i| ≤ 1) (N : ℕ) :
    2 * |∑ i ∈ range N, H i| ≤ |∑ i ∈ range N, (H i + H (i+1))| + 2 := by
  have e := sum_range_succ' H N
  rw [sum_range_succ] at e
  nth_rw 1 [← abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [← abs_mul]
  have u : 2 * ∑ i ∈ range N, H i =
      (∑ i ∈ range N, (H i + H (i+1))) + (H 0 - H N) := by
    rw [sum_add_distrib]
    linarith
  rw [u]
  refine (abs_add_le ..).trans ?_
  have v := abs_sub_le (H 0) 0 (H N)
  simp only [sub_zero,zero_sub,abs_neg] at v
  linarith [h 0,h N]

def sgn (a : Bool) : ℝ := if a then -1 else 1
def f (n : ℕ) : ℝ := sgn (t n)

theorem f_abs (i : ℕ) : |f i| = 1 := by
  unfold f sgn
  split <;> simp

theorem sum_ancestral (k p a B : ℕ) :
    |∑ i ∈ range B, f (3^k*(p*i)+a)| =
    |∑ i ∈ range B, f (2^k*p*i+back k a)| := by
  simp only [f,t_shift,mul_assoc]
  cases h : (t a ^^ t (back k a))
  · simp
  · have u (b : Bool) : sgn (true ^^ b) = -sgn b := by cases b <;> simp [sgn]
    simp only [u,sum_neg_distrib,abs_neg]

def Bound (b : ℝ) := ∀ p : ℕ, Nat.Coprime 3 p →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d N : ℕ, |∑ i ∈ range N, f (p*i+d)| ≤ b*N+C

theorem bound_one : Bound 1 := by
  intro p _
  refine ⟨0,le_rfl,fun d N => ?_⟩
  simpa using (abs_sum (H:=fun i => f (p*i+d)) (b:=1) (fun i => (f_abs _).le) N)

end SQ
