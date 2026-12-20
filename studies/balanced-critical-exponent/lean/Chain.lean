import Mesh

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

/-- Every step protects an interval of overlap lengths. The second component
is the ratio of the smaller to the larger column error. -/
def Covered (g : Palette) : ℕ → Node → ℝ → Prop
  | 0, _, z => 0 < z ∧ z < 1
  | k+1, N, z => N.safe g z ∧ ∃ b t, z = branch b t ∧ Covered g k (N.step b) t

def Sustain (g : Palette) (N : Node) (z : ℝ) := ∀ k, Covered g k N z

theorem Covered.bounds {g : Palette} {k : ℕ} {N : Node} {z : ℝ}
    (h : Covered g k N z) : 0 < z ∧ z < 1 := by
  induction k generalizing N z with
  | zero => exact h
  | succ k ih =>
    rw [Covered] at h
    obtain ⟨_,b,t,rfl,u⟩ := h
    exact branch_bounds (ih u).1 b

theorem prepend {g : Palette} {N : Node} {b : Bool} {t : ℝ}
    (s : N.safe g (branch b t)) (h : Sustain g (N.step b) t) :
    Sustain g N (branch b t) := by
  intro k
  cases k with
  | zero => exact branch_bounds (h 0).bounds.1 _
  | succ k => exact ⟨s,b,t,rfl,h k⟩

theorem protection {g : Palette} {c : Clock} {i p r : ℕ} (h : Copy g c i p r)
    (a : g.a ∣ c.da i p) (b : g.M ∣ c.db i p)
    {k : ℕ} {N : Node} {z : ℝ} (reg : N.regular)
    (al : N.aligned c z) (s : Covered g k N z)
    (lo : N.L.len+N.R.len ≤ r+1) (hi : r+1 < k + (N.L.len+N.R.len)) :
    g.D*r ≤ p := by
  induction k generalizing N z with
  | zero => omega
  | succ k ih =>
    rw [Covered] at s
    obtain ⟨safe,d,t,rfl,next⟩ := s
    rcases le_or_gt ((N.step d).L.len+(N.step d).R.len) (r+1) with l|l
    · apply ih (step_regular reg d) (step_aligned al next.bounds.1 next.bounds.2) next l
      rw [step_len]
      have := reg.1
      omega
    · obtain ⟨u,v,u0,uv,lat,near,per⟩ := coords reg al h.pos a b (h.mesh reg al lo)
      rw [← per]
      apply le_trans _ (safe u v u0 uv lat near)
      rw [step_len] at l
      exact Nat.mul_le_mul_left _ (by omega)

theorem construct {g : Palette} {q : ℕ} {t : ℝ} (tune : Tuned g q t)
    (all : Sustain g (root q) t) : Upper g.d := by
  have q4 : 4 ≤ q := by have := g.hn; rcases tune.1 with h|h <;> omega
  have y4 : (4 : ℝ) ≤ q := by exact_mod_cast q4
  let c : Clock := ⟨q+t,by linarith [tune.2.1]⟩
  refine ⟨g.word c,g.balanced c,?_⟩
  intro i p r hp w
  have h : Copy g c i p r := ⟨hp,w⟩
  by_contra! bad
  obtain ⟨qr,a,b⟩ := h.remaining tune rfl bad
  have a0 := root_aligned (show 0 < q by omega) (show c.y = q+t from rfl)
    tune.2.1 tune.2.2.1
  exact not_le.mpr bad (protection h a b root_regular a0 (all (r+2)) (by
    rw [root_len (by omega)]
    change q + (0+1) ≤ r+1
    omega) (by omega))
end Node

end
end Balance
