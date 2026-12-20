import Appell

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def f (n : ℕ) : ℚ := Nat.fib n

def S (m n : ℕ) := ∑ i ∈ Ico 1 (n+1), (i:ℚ)^m * f i

def Source (M N c : ℕ → ℚ) : Prop :=
  ∀ m n : ℕ, S m n = ledin M m n*f n + ledin N m n*f (n+1) + c m

theorem telescope (g : ℚ[X]) (n : ℕ) :
    (∑ i ∈ Ico 1 (n+1), (D g).eval (i:ℚ) * f i) =
      (taylor 1 g).eval (n:ℚ)*f n+g.eval (n:ℚ)*f (n+1)-g.eval 0 := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    have z : f (n+2) = f n+f (n+1) := by simp [f,Nat.fib_add_two]
    rw [sum_Ico_succ_top (by omega),ih,apply_D,eval_sub,eval_add,taylor_eval,taylor_eval,taylor_eval,z]
    push_cast
    rw [show (n:ℚ)+1+ -1=n by ring]
    ring

theorem representation (m n : ℕ) : S m n =
    (U m).eval (n:ℚ)*f n+(V m).eval (n:ℚ)*f (n+1)+K m := by
  have e := telescope (V m) n
  simp only [V,right_inv,eval_pow,eval_X] at e
  simpa only [S,U,V,K,sub_eq_add_neg] using e

theorem exists_source : Source (numbers U) (numbers V) K := by
  intro m n
  rw [expansion appU,expansion appV,representation]

theorem last {M N : ℕ → ℚ} (h : ∀ j, j<m → M j=N j) (n : ℕ) :
    ledin M m n - ledin N m n=(-1:ℚ)^m * (M m-N m) := by
  rw [ledin,ledin,sum_range_succ,sum_range_succ]
  have e : (∑ j ∈ range m,(-1:ℚ)^j * m.choose j * M j * (n:ℚ)^(m-j)) =
      ∑ j ∈ range m,(-1:ℚ)^j * m.choose j * N j * (n:ℚ)^(m-j) := by
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
  rw [e]
  simp
  ring

theorem unique {M N c M' N' c' : ℕ → ℚ} (p : Source M N c) (q : Source M' N' c') (m : ℕ) :
    M m=M' m ∧ N m=N' m ∧ c m=c' m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have e (n : ℕ) : ((-1:ℚ)^m * (M m-M' m))*f n+
        ((-1:ℚ)^m * (N m-N' m))*f (n+1)+(c m-c' m)=0 := by
      rw [←last (fun j h => (ih j h).1) n,← last (fun j h => (ih j h).2.1) n]
      linarith [p m n,q m n]
    have s := e 0
    have t := e 1
    have u := e 2
    norm_num [f,Nat.fib] at s t u
    have d : (-1:ℚ)^m≠0 := by simp
    exact ⟨mul_left_cancel₀ d (by linarith),mul_left_cancel₀ d (by linarith),by linarith⟩

end
end Ledin
