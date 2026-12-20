import Digits
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace SQ

/-- m agreements at distance p. The whole factor has length m+p. -/
def Agree (w : Word) (i p m : ℕ) : Prop :=
  ∀ j, j < m → w (i+j) = w (i+j+p)

theorem Agree.edge {w : Word} {i p m a : ℕ} (h : Agree w i p m)
    (hl : i ≤ a) (hu : a+1 < i+m) :
    (w a = w (a+1) ↔ w (a+p) = w (a+p+1)) := by
  have f := h (a-i) (by omega)
  have g := h (a+1-i) (by omega)
  rw [show i+(a-i)=a by omega] at f
  rw [show i+(a+1-i)=a+1 by omega, show a+1+p=a+p+1 by omega] at g
  rw [f,g]

theorem t_equal (n : ℕ) (hn : n%3=0) : t n = t (n+1) := by
  rw [t_rule n,t_rule (n+1),ite_eq_right (by omega),ite_eq_right (by omega)]
  congr 1
  omega

theorem t_different (n : ℕ) (hn : n%9=1 ∨ n%9=5) : t n ≠ t (n+1) := by
  have h : 2*(n+1)/3=2*n/3+1 := by omega
  have j : 2*n/3%3=0 := by omega
  rw [t_rule n,t_rule (n+1),h,← t_equal (2*n/3) j]
  split <;> split <;> first | omega | simp

theorem interval_residue (i u : ℕ) (h : u < 9) :
    ∃ a, i ≤ a ∧ a ≤ i+8 ∧ a%9=u := by
  by_cases c : i%9 ≤ u
  · exact ⟨9*(i/9)+u,by omega,by omega,by omega⟩
  · exact ⟨9*(i/9+1)+u,by omega,by omega,by omega⟩

theorem t_short {i p m : ℕ} (h : Agree t i p m) (hp : p%3≠0) : m ≤ 9 := by
  by_contra! bad
  obtain ⟨a,ha,he,hr⟩ := interval_residue i
    (((if p%3=1 then 1 else 5) + 9 - p%9)%9) (by omega)
  exact (t_different (a+p) (by split at hr <;> omega))
    ((h.edge ha (by omega)).mp (t_equal _ (by split at hr <;> omega)))


open Finset

def back : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => back k (2*n/3)

theorem back_mono (k : ℕ) : Monotone (back k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro a b h
    exact ih (show 2*a/3 ≤ 2*b/3 by omega)

theorem back_shift (k a n : ℕ) : back k (3^k*n+a) = 2^k*n + back k a := by
  induction k generalizing a n with
  | zero => simp [back]
  | succ k ih =>
    rw [back,back,pow_succ,pow_succ,show 3^k*3*n=3*(3^k*n) by ring,
      show 2*(3*(3^k*n)+a)/3=3^k*(2*n)+2*a/3 by rw [mul_left_comm (3^k) 2 n];omega,
      ih,mul_assoc]

theorem t_shift (k a n : ℕ) :
    t (3^k*n+a) = (t a ^^ t (back k a) ^^ t (2^k*n+back k a)) := by
  induction k generalizing a n with
  | zero => simp [back]
  | succ k ih =>
    rw [pow_succ,pow_succ,show 3^k*3*n=3*(3^k*n) by ring,t_rule (3*(3^k*n)+a),
      show (3*(3^k*n)+a)%3=a%3 by omega,
      show 2*(3*(3^k*n)+a)/3=3^k*(2*n)+2*a/3 by rw [mul_left_comm (3^k) 2 n];omega,
      ih,t_rule a,back,mul_assoc]
    split
    · cases t (2*a/3) <;> cases t (back k (2*a/3)) <;>
        cases t (2^k*(2*n)+back k (2*a/3)) <;> rfl
    · rfl

structure Profile (w : Word) (M p : ℕ) (R : ℕ → ℕ) : Prop where
  mono : Monotone R
  drift (a : ℕ) : R (M+a) = p + R a
  formula (a n : ℕ) : w (M*n+a) = (w a ^^ t (R a) ^^ t (p*n+R a))

theorem profile_t (k : ℕ) : Profile t (3^k) (2^k) (back k) :=
  ⟨back_mono k,fun a => by simpa using back_shift k a 1,t_shift k⟩

theorem profile_x (k : ℕ) : Profile X (3^(k+1)) (2^k) (fun a => back k (a/3)) := by
  constructor
  · exact fun _ _ h => back_mono _ (Nat.div_le_div_right h)
  · intro a
    rw [pow_succ,show (3^k*3+a)/3=3^k+a/3 by omega,(profile_t k).drift]
  · intro a n
    rw [pow_succ,show 3^k*3*n=3*(3^k*n) by ring,x_rule (3*(3^k*n)+a),
      show (3*(3^k*n)+a)%3=a%3 by omega,
      show (3*(3^k*n)+a)/3=3^k*n+a/3 by omega,t_shift,x_rule a]
    split
    · cases t (a/3) <;> cases t (back k (a/3)) <;>
        cases t (2^k*n+back k (a/3)) <;> rfl
    · rfl

theorem Profile.gap_sum {w : Word} {M p : ℕ} {R : ℕ → ℕ}
    (h : Profile w M p R) (r : ℕ) :
    ∑ j ∈ range M, (R (j+r)-R j) = r*p := by
  have u := sum_range_add R r M
  rw [add_comm r M,sum_range_add R M r] at u
  simp only [h.drift,add_comm r,sum_add_distrib,sum_const,card_range,smul_eq_mul] at u
  have v : ∑ j ∈ range M, (R (j+r)-R j+R j) = ∑ j ∈ range M, R (j+r) :=
    sum_congr rfl fun j _ => Nat.sub_add_cancel (h.mono (Nat.le_add_right _ _))
  rw [sum_add_distrib] at v
  omega

end SQ
