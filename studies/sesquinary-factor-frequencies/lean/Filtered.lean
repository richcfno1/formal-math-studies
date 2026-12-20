import Denominators

noncomputable section
namespace SQ

def filtered (P : Test) (w : Word) (p d u N : ℕ) :=
  rate P w p (p*u+d) N

theorem filtered_step (P : Test) (x : Bool) (p d : ℕ) :
    filtered P (seq x) (3*p) d = filtered (pull x d P) t (step x*p) (pos x d) := by
  funext u N
  have e (i : ℕ) : 3*p*i+(3*p*u+d) = 3*(p*(i+u))+d := by ring
  simp only [filtered,rate,meas,e]
  simp only [block_seq,pull]
  simp only [mul_add,mul_assoc,add_assoc]

theorem coprime_three {p : ℕ} (hp : p%3 ≠ 0) : Nat.Coprime 3 p := by
  change Nat.gcd 3 p = 1
  rw [Nat.gcd_rec]
  have h : p%3=1 ∨ p%3=2 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem Uniform.filtered_uniform {P : Test} {w : Word} {p : ℕ} {c : ℝ}
    (h : Uniform (rate P w p) c) (d : ℕ) : Uniform (filtered P w p d) c := by
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  exact ⟨K,fun N hn u => hK N hn (p*u+d)⟩

theorem denominated {P : Test} {l : ℕ} (h : Local P l) (g : Integral P) (x : Bool) :
    Fits (μ (seq x) P) (3*den l) := by
  cases x
  · obtain ⟨a,ha⟩ := denom_t h g
    refine ⟨3*a,?_⟩
    change (↑(3*a:ℕ):ℝ) = _ * μ t P
    push_cast
    rw [ha,mul_assoc]
  · exact denom_x h g

theorem all_steps {l p : ℕ} (hp : 0 < p) (P : Test) (h : Local P l) (g : Integral P)
    (x : Bool) (d : ℕ) :
    ∃ c : ℝ, Fits c (3*den l) ∧ Uniform (filtered P (seq x) p d) c ∧
      Uniform (filtered (swap P) (seq x) p d) c := by
  induction p using Nat.strong_induction_on generalizing P x d with
  | ind p ih =>
    by_cases he : p%3 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, p=3*k := ⟨p/3,by omega⟩
      have hl : step x*k < 3*k := by cases x <;> simp [step] <;> omega
      have hc : 0 < step x*k := by cases x <;> simp [step] <;> omega
      have hr := ih _ hl hc (pull x d P) (h.pull_local x d) (g.pull_integral x d) false (pos x d)
      rw [filtered_step,filtered_step,pull_swap]
      exact hr
    · have hu := system_seq x
      have hc := coprime_three he
      have hv := hu.uniform h.swap_local hc
      rw [(hu.uniform_one h).2] at hv
      exact ⟨_,denominated h g x,(hu.uniform h hc).filtered_uniform d,hv.filtered_uniform d⟩

end SQ
