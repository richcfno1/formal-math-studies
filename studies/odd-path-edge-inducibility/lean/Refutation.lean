import Padding
import Rigidity

/-! A fixed gap along the multiples of k+1 contradicts Conjecture 10
for each odd k at least nine. -/
namespace OddPaths
open Filter Topology
noncomputable section
variable {k r t : ℕ}

theorem scale (e : k+1=2*r) (t : ℕ) :
    claimed k ((k+1)*t) = 4*(t:ℝ)^r := by
  have d : (k+1)/2=r := by omega
  have a : (k:ℝ)+1 ≠ 0 := by positivity
  rw [claimed,d,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm ((k:ℝ)+1),mul_div_cancel_right₀ _ a]

theorem ratio (h : 4 ≤ k) (e : k+1=2*r) (p : 0<t) :
    (r:ℝ)/4 ≤ (rho k ((k+1)*t) : ℝ) / claimed k ((k+1)*t) := by
  have le : r*t^r ≤ rho k ((k+1)*t) := by
    refine le_trans ?_ (lower h e p)
    calc
      _ = r*t*t^(r-1) := by
        rw [mul_assoc,mul_comm t,← pow_succ,show r-1+1=r by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have x : (r:ℝ)*(t:ℝ)^r ≤ (rho k ((k+1)*t) : ℝ) := by exact_mod_cast le
  rw [scale e]
  apply (le_div_iff₀ (by positivity : 0 < 4*(t:ℝ)^r)).mpr
  linarith

theorem fails (h : 9 ≤ k) (o : Odd k) : ¬ prediction k := by
  obtain ⟨l,w⟩ := o
  let r := l+1
  have e : k+1 = 2*r := by unfold r; omega
  have q : 1 < (r:ℝ)/4 := by
    have m : (5:ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
    linarith
  intro f
  obtain ⟨N,g⟩ := eventually_atTop.mp (Tendsto.eventually_lt_const q f)
  have m : N ≤ (k+1)*(N+1) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  exact not_lt_of_ge (ratio (by omega) e (Nat.succ_pos N)) (g _ m)

theorem counterexample : ¬ Conjecture10 := by
  intro c
  have o : Odd 9 := ⟨4,rfl⟩
  exact fails (by decide) o (c 9 (by decide) o)

theorem nine (t : ℕ) (p : 0<t) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V),
      G.size = 10*t ∧ G.copies 9 = 5*(t+1)*t^4 :=
  ⟨_,inferInstance,inferInstance,cycle (parts 9 t) (by decide),
    construction_size _ (r := 5) rfl _,construction_count _ (r := 5) rfl p⟩

end
end OddPaths
