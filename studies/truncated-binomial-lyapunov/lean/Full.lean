import Center

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def z (n i : ℕ) : ℝ := 2*(i:ℝ)-n
def M (n p : ℕ) : ℝ := total n n (fun i => z n i^p)

theorem pascal (n : ℕ) (f : ℕ → ℝ) :
    total (n+1) (n+1) f = total n n (fun i => f i + f (i+1)) := by
  rw [total_add,total,sum_range_succ']
  have a (i : ℕ) : w (n+1) (i+1) = w n i+w n (i+1) := by
    simp [w,Nat.choose_succ_succ]
  simp_rw [a,add_mul,sum_add_distrib]
  rw [add_right_comm,add_comm]
  have e : total n n f = (∑ i ∈ range (n+1), w n (i+1)*f (i+1))+w (n+1) 0*f 0 := by
    rw [total,sum_range_succ' (fun i => w n i*f i),sum_range_succ (fun i => w n (i+1)*f (i+1))]
    simp [w]
  rw [e,total]
  ring

theorem mass (n : ℕ) : Z (n+1) (n+1) = 2*Z n n := by
  have e := pascal n (fun _ => 1)
  rw [constant,constant] at e
  linarith

theorem evolve (n p : ℕ) :
    M (n+1) p = total n n (fun i => (z n i-1)^p + (z n i+1)^p) := by
  rw [M,pascal]
  congr 1
  funext i
  unfold z
  push_cast
  ring

theorem m2 (n : ℕ) : M n 2 = n*Z n n := by
  induction n with
  | zero => norm_num [M,total,z]
  | succ n ih =>
    have e (i : ℕ) : (z n i-1)^2+(z n i+1)^2 = 2*z n i^2+2 := by ring
    rw [evolve]
    simp_rw [e]
    rw [total_add,scale,constant,← M,ih,mass]
    push_cast
    ring

theorem m4 (n : ℕ) : M n 4 = (3*(n:ℝ)^2-2*n)*Z n n := by
  induction n with
  | zero => norm_num [M,total,z]
  | succ n ih =>
    have e (i : ℕ) : (z n i-1)^4+(z n i+1)^4 = 2*z n i^4+12*z n i^2+2 := by ring
    rw [evolve]
    simp_rw [e]
    rw [total_add,total_add,scale,scale,constant,← M,← M,ih,m2,mass]
    push_cast
    ring

theorem m6 (n : ℕ) : M n 6 = (15*(n:ℝ)^3-30*(n:ℝ)^2+16*n)*Z n n := by
  induction n with
  | zero => norm_num [M,total,z]
  | succ n ih =>
    have e (i : ℕ) : (z n i-1)^6+(z n i+1)^6 =
        2*z n i^6+30*z n i^4+30*z n i^2+2 := by ring
    rw [evolve]
    simp_rw [e]
    rw [total_add,total_add,total_add,scale,scale,scale,constant,← M,← M,← M,ih,m4,m2,mass]
    push_cast
    ring

end
end Bins
