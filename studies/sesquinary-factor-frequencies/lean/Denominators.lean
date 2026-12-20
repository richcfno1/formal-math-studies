import PairMeans
noncomputable section
namespace SQ

def den : ℕ → ℕ
  | 0 => 10
  | 1 => 10
  | 2 => 10
  | 3 => 80
  | n+4 => 3*den (2*(n+4)/3+1)
termination_by l => l
decreasing_by omega

theorem den_pos (l : ℕ) : 0 < den l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h : l < 4
    · have hs : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
      rcases hs with rfl | rfl | rfl | rfl <;> rw [den] <;> decide
    · obtain ⟨k,rfl⟩ : ∃ k, l=k+4 := ⟨l-4,by omega⟩
      rw [den]
      exact Nat.mul_pos (by decide) (ih _ (by omega))

def Integral (P : Test) := ∀ u, ∃ a : ℕ, (a:ℝ) = P u
def Fits (x : ℝ) (D : ℕ) := ∃ a : ℕ, (a:ℝ) = D*x

variable {P : Test} {l : ℕ}

theorem Integral.pull_integral (g : Integral P) (x : Bool) (d : ℕ) : Integral (pull x d P) :=
  fun _ => g _

theorem denom_two (h : Local P 2) (g : Integral P) : Fits (μ t P) 10 := by
  obtain ⟨a,ha⟩ := g (seed false false)
  obtain ⟨b,hb⟩ := g (seed false true)
  obtain ⟨c,hc⟩ := g (seed true false)
  obtain ⟨d,hd⟩ := g (seed true true)
  refine ⟨3*a+2*b+2*c+3*d,?_⟩
  push_cast
  rw [ha,hb,hc,hd,mean_t2 h]
  ring

theorem boundary_three (h : Local P 3) (g : Integral P) :
    Fits (3*μ t P - μ t (pull false 1 P)) 10 := by
  have h0 : Local (pull false 0 P) 2 := by
    apply h.reduce
    intro j hj
    simp [pos]
    omega
  have h2 : Local (pull false 2 P) 2 := by
    apply h.reduce
    intro j hj
    simp [pos]
    omega
  obtain ⟨a,ha⟩ := denom_two h0 (g.pull_integral _ _)
  obtain ⟨b,hb⟩ := denom_two h2 (g.pull_integral _ _)
  have e := recurrence h false
  change 3*μ t P = _ at e
  refine ⟨a+b,?_⟩
  rw [Nat.cast_add,ha,hb]
  push_cast
  linarith

theorem denom_three (h : Local P 3) (g : Integral P) : Fits (μ t P) 80 := by
  obtain ⟨a,ha⟩ := boundary_three h g
  obtain ⟨b,hb⟩ := boundary_three (h.pull_local false 1) (g.pull_integral _ _)
  refine ⟨3*a+b,?_⟩
  rw [pull_inv h le_rfl] at hb
  push_cast at ha hb ⊢
  linarith

theorem denom_step (h : Local P l) (x : Bool) {D : ℕ}
    (hD : ∀ r : ℕ, r < 3 → Fits (μ t (pull x r P)) D) :
    Fits (μ (seq x) P) (3*D) := by
  obtain ⟨a,ha⟩ := hD 0 (by decide)
  obtain ⟨b,hb⟩ := hD 1 (by decide)
  obtain ⟨c,hc⟩ := hD 2 (by decide)
  refine ⟨a+b+c,?_⟩
  push_cast
  rw [ha,hb,hc,mul_comm 3 (D:ℝ),mul_assoc (D:ℝ) 3,recurrence h x]
  ring

theorem denom_t (h : Local P l) (g : Integral P) : Fits (μ t P) (den l) := by
  induction l using Nat.strong_induction_on generalizing P with
  | ind l ih =>
    by_cases he : l ≤ 2
    · have e : den l = 10 := by
        have hs : l=0 ∨ l=1 ∨ l=2 := by omega
        rcases hs with rfl | rfl | rfl <;> rw [den]
      rw [e]
      exact denom_two (h.weaken he) g
    by_cases ho : l = 3
    · subst l
      rw [den]
      exact denom_three h g
    obtain ⟨k,rfl⟩ : ∃ k, l=k+4 := ⟨l-4,by omega⟩
    rw [den]
    apply denom_step h false
    intro r hr
    apply ih _ (by omega) (P:=pull false r P) _ (g.pull_integral _ _)
    apply h.reduce
    intro j hj
    simp [pos]
    omega

theorem denom_x (h : Local P l) (g : Integral P) : Fits (μ X P) (3*den l) :=
  denom_step h true (fun r _ => denom_t (h.pull_local true r) (g.pull_integral _ _))

end SQ
