import Chain

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

/-- All positive integer determinants between return vectors are at least
aM. This stays true in every unimodular column basis. -/
theorem separation {N : Node} (reg : N.regular) {g : Palette} {x y u v : ℕ}
    (xy : N.lattice g x y) (uv : N.lattice g u v) (orient : x*v < y*u) :
    g.a*g.M ≤ y*u-x*v := by
  have left : g.a*g.M ∣ (x*N.L.a + y*N.R.a)*(u*N.L.b + v*N.R.b) :=
    Nat.mul_dvd_mul xy.1 uv.2
  have right : g.a*g.M ∣ (x*N.L.b + y*N.R.b)*(u*N.L.a + v*N.R.a) := by
    rw [Nat.mul_comm]
    exact Nat.mul_dvd_mul xy.2 uv.1
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt orient)
  rcases reg.2.2 with e|e
  · have d : (x*N.L.b+y*N.R.b)*(u*N.L.a+v*N.R.a) -
        (x*N.L.a+y*N.R.a)*(u*N.L.b+v*N.R.b) = y*u-x*v := by
      have h : (x*N.L.b+y*N.R.b)*(u*N.L.a+v*N.R.a) + x*v =
          (x*N.L.a+y*N.R.a)*(u*N.L.b+v*N.R.b) + y*u := by
        have z := congrArg (· * (y*u)) e
        have w := congrArg (· * (x*v)) e
        linarith
      omega
    rw [← d]
    exact Nat.dvd_sub right left
  · have d : (x*N.L.a+y*N.R.a)*(u*N.L.b+v*N.R.b) -
        (x*N.L.b+y*N.R.b)*(u*N.L.a+v*N.R.a) = y*u-x*v := by
      have h : (x*N.L.a+y*N.R.a)*(u*N.L.b+v*N.R.b) + x*v =
          (x*N.L.b+y*N.R.b)*(u*N.L.a+v*N.R.a) + y*u := by
        have z := congrArg (· * (y*u)) e
        have w := congrArg (· * (x*v)) e
        linarith
      omega
    rw [← d]
    exact Nat.dvd_sub left right

def Wide (g : Palette) (N : Node) : Prop :=
  (∀ u v, N.lattice g u v → 0 < u → 0 < v → 40*g.D ≤ (u+v)^2) ∧
  (∀ u v, N.lattice g u v → 0 < u+v → 40*g.D ≤ (2*(u+v))^2)

def Side (g : Palette) (N : Node) : Prop :=
  ∀ u v, N.lattice g u v → 0 < v → v < u → 40*g.D ≤ u^2

def Threat (g : Palette) (N : Node) : Prop :=
  ∃ u v, N.lattice g u v ∧ 0 < u ∧ u < v ∧ v^2 < 40*g.D

theorem square_product {u v H : ℕ} (h : u^2 < H) (k : v^2 < H) : u*v < H := by
  rcases le_total u v with z|z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ z) (by simpa [pow_two] using k)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ z) (by simpa [pow_two] using h)

theorem forced {g : Palette} {N : Node} (reg : N.regular)
    (large : 2*(40*g.D) ≤ g.a*g.M) (h : Threat g N) : Side g N := by
  obtain ⟨x,y,xy,hx,hxy,yh⟩ := h
  intro u v uv hv vu
  by_contra! uh
  have o : x*v < y*u := Nat.mul_lt_mul_of_lt_of_lt hxy vu
  have := separation reg xy uv o
  have := square_product yh uh
  omega

theorem free_after {g : Palette} {N : Node} (reg : N.regular)
    (large : 2*(40*g.D) ≤ g.a*g.M) (h : Threat g N) : Side g (N.step true) := by
  obtain ⟨x,y,xy,hx,hxy,yh⟩ := h
  intro u v uv hv vu
  by_contra! uh
  rw [up] at uv
  change N.lattice g (u+v) u at uv
  have o : x*u < y*(u+v) := Nat.mul_lt_mul_of_lt_of_lt hxy (by omega)
  have := separation reg xy uv o
  have := square_product yh uh
  have := Nat.mul_le_mul_left y vu.le
  rw [Nat.mul_add] at *
  omega

theorem swapping {N : Node} {g : Palette} (h : ¬Side g (N.step true)) :
    Threat g (N.step false) := by
  unfold Side at h
  push Not at h
  obtain ⟨u,v,uv,hv,vu,z⟩ := h
  refine ⟨v,u,?_,hv,vu,z⟩
  rw [up] at uv ⊢
  rw [Nat.add_comm v u]
  exact uv

theorem wide_next {N : Node} {g : Palette} (h : Wide g N) (s : Side g N) (b : Bool) :
    Wide g (N.step b) := by
  constructor
  · intro u v uv hu hv
    rw [up] at uv
    apply s _ _ uv <;> split <;> omega
  · intro u v uv z
    rw [up] at uv
    by_cases w : (if b then u else v) = 0
    · rw [w] at uv
      simpa using h.2 (u+v) 0 uv (by omega)
    have k := h.1 _ _ uv z (Nat.pos_of_ne_zero w)
    exact k.trans (Nat.pow_le_pow_left (by split <;> omega) _)

structure Ready (g : Palette) (N : Node) : Prop where
  reg : N.regular
  wide : Wide g N
  side : Side g N
  left : N.L.len ≤ 3*N.R.len
  right : N.R.len ≤ 2*N.L.len
  reason : N.L.len < N.R.len → Threat g N

theorem choose_step {g : Palette} (large : 2*(40*g.D) ≤ g.a*g.M)
    {N : Node} (r : Ready g N) : ∃ b, Ready g (N.step b) := by
  have l := r.left
  have h := r.right
  by_cases s : Side g (N.step true)
  · refine ⟨true,step_regular r.reg _,wide_next r.wide r.side _,s,?_,?_,?_⟩
    all_goals simp only [step,↓reduceIte,Ray.len_plus]; omega
  have le : N.R.len ≤ N.L.len :=
    le_of_not_gt fun z => s (free_after r.reg large (r.reason z))
  have t := swapping s
  exact ⟨false, step_regular r.reg _,wide_next r.wide r.side _,
    forced (step_regular r.reg _) large t,
    by simp only [step,Bool.false_eq_true,↓reduceIte,Ray.len_plus]; omega,
    by simp only [step,Bool.false_eq_true,↓reduceIte,Ray.len_plus]; omega,fun _ => t⟩
end Node

end
end Balance
