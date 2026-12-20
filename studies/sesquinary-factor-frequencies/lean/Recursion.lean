import Means

noncomputable section
namespace SQ
open Finset Filter Topology

/-- true for X, false for t. -/
def seq (x : Bool) : Word := if x then X else t
def step (x : Bool) : ℕ := if x then 1 else 2
def pos (x : Bool) (n : ℕ) := if x then n/3 else 2*n/3
def block (x : Bool) (d : ℕ) (u : Word) : Word := fun j =>
  let a := u (pos x (d+j) - pos x d)
  if (d+j)%3=(if x then 1 else 2) then !a else a

def pull (x : Bool) (d : ℕ) (P : Test) : Test := fun u => P (block x d u)

theorem step_coprime (x : Bool) : Nat.Coprime 3 (step x) := by cases x <;> decide

theorem system_seq (x : Bool) : System (seq x) (if x then 1 else 0) := by
  cases x
  · exact system_t
  · exact system_x

theorem block_seq (x : Bool) (n d : ℕ) :
    tail (seq x) (3*n+d) = block x d (tail t (step x*n+pos x d)) := by
  funext j
  cases x
  · simp only [tail,seq,block,pos,step,Bool.false_eq_true,ite_false]
    rw [t_rule,show (3*n+d+j)%3=(d+j)%3 by omega,
      show 2*(3*n+d+j)/3=2*n+2*d/3+(2*(d+j)/3-2*d/3) by omega]
  · simp only [tail,seq,block,pos,step,ite_true,one_mul]
    rw [x_rule,show (3*n+d+j)%3=(d+j)%3 by omega,
      show (3*n+d+j)/3=n+d/3+((d+j)/3-d/3) by omega]

variable {P : Test} {l m : ℕ}

theorem Local.reduce (h : Local P l) (x : Bool) (d : ℕ)
    (ht : ∀ j, j < l → pos x (d+j)-pos x d < m) :
    Local (pull x d P) m := by
  refine ⟨fun _ => h.unit _,?_⟩
  intro u v e
  apply h.localize
  intro j hj
  simp only [block,e _ (ht j hj)]

theorem Local.pull_local (h : Local P l) (x : Bool) (d : ℕ) : Local (pull x d P) l := by
  apply h.reduce
  intro j hj
  cases x <;> simp only [pos,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem pull_swap (P : Test) (x : Bool) (d : ℕ) :
    pull x d (swap P) = swap (pull x d P) := by
  funext u
  unfold pull swap
  apply congrArg P
  funext j
  simp only [neg,block]
  cases x <;> simp <;> split <;> simp

theorem pull_rate (P : Test) (x : Bool) (p d N : ℕ) :
    rate P (seq x) (3*p) d N = rate (pull x d P) t (step x*p) (pos x d) N := by
  simp only [rate,meas,mul_assoc,block_seq,pull]

theorem phase_limit (h : Local P l) (x : Bool) (d : ℕ) :
    Tendsto (rate P (seq x) 3 d) atTop (𝓝 (μ t (pull x d P))) := by
  have a := (system_t.uniform (h.pull_local x d) (step_coprime x)).tendsto (pos x d)
  have e : rate P (seq x) 3 d = rate (pull x d P) t (step x) (pos x d) := by
    funext n
    simpa using pull_rate P x 1 d n
  rw [e]
  exact a

theorem recurrence (h : Local P l) (x : Bool) :
    3 * μ (seq x) P = μ t (pull x 0 P) + μ t (pull x 1 P) + μ t (pull x 2 P) := by
  have ha := (system_seq x).scaled_limit h (by decide : 0 < 3)
  have hb := ((phase_limit h x 0).add (phase_limit h x 1)).add (phase_limit h x 2)
  norm_num [sum_range_succ] at ha
  exact tendsto_nhds_unique ha hb

end SQ
