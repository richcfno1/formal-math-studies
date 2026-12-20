import Local

namespace Balance

open Finset
open scoped Classical
noncomputable section

structure Ray where
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

namespace Ray
def len (u : Ray) := u.a + u.b
def plus (u v : Ray) : Ray := ⟨u.a+v.a,u.b+v.b⟩
def err (u : Ray) (c : Clock) : ℝ := u.len - u.a*c.y

theorem len_plus (u v : Ray) : (u.plus v).len = u.len + v.len := by
  simp only [len,plus]
  omega

theorem err_plus (u v : Ray) (c : Clock) :
    (u.plus v).err c = u.err c + v.err c := by
  unfold err
  rw [len_plus]
  simp only [plus, Nat.cast_add]
  ring
end Ray

/-- Ordered adjacent columns. The first always has smaller absolute error. -/
structure Node where
  L : Ray
  R : Ray
  deriving DecidableEq, Repr

namespace Node

def root (q : ℕ) : Node := ⟨⟨1,q-1⟩,⟨0,1⟩⟩

def step (N : Node) (b : Bool) : Node :=
  if b then ⟨N.L.plus N.R,N.L⟩ else ⟨N.L,N.L.plus N.R⟩

def ulen (N : Node) (u v : ℕ) := u*N.L.len + v*N.R.len

def lattice (N : Node) (g : Palette) (u v : ℕ) : Prop :=
  g.a ∣ u*N.L.a + v*N.R.a ∧ g.M ∣ u*N.L.b + v*N.R.b

def regular (N : Node) : Prop :=
  0 < N.L.len ∧ 0 < N.R.len ∧
    (N.L.a*N.R.b = N.L.b*N.R.a+1 ∨ N.L.b*N.R.a = N.L.a*N.R.b+1)

def aligned (N : Node) (c : Clock) (z : ℝ) : Prop :=
  0 < z ∧ z < 1 ∧ N.L.err c + z*N.R.err c = 0

def safe (N : Node) (g : Palette) (z : ℝ) : Prop :=
  ∀ u v, 0 < u → v ≤ u → N.lattice g u v → |(u : ℝ)*z - v| < 1 →
    g.D*(2*N.L.len+N.R.len-2) ≤ N.ulen u v

theorem root_regular {q : ℕ} : (root q).regular := by
  simp [regular, root, Ray.len]

theorem root_len {q : ℕ} (hq : 0 < q) : (root q).L.len = q := by
  simp only [root,Ray.len]
  omega

theorem root_aligned {q : ℕ} (hq : 0 < q) {c : Clock} {z : ℝ}
    (pace : c.y = q+z) (z0 : 0 < z) (z1 : z < 1) : (root q).aligned c z := by
  refine ⟨z0,z1,?_⟩
  unfold Ray.err
  rw [root_len hq]
  simp [root,Ray.len,pace]

theorem step_len (N : Node) (b : Bool) :
    (N.step b).L.len+(N.step b).R.len = 2*N.L.len+N.R.len := by
  cases b <;> simp only [step,Bool.false_eq_true,↓reduceIte, Ray.len_plus] <;> omega

theorem step_regular {N : Node} (h : N.regular) (b : Bool) :
    (N.step b).regular := by
  obtain ⟨l,r,z⟩ := h
  cases b <;> simp only [regular,step,Bool.false_eq_true,↓reduceIte, Ray.len_plus]
  · refine ⟨l,by omega,?_⟩
    simp only [Ray.plus]
    rcases z with z|z
    · left; nlinarith
    · right; nlinarith
  · refine ⟨by omega,l,?_⟩
    simp only [Ray.plus]
    rcases z with z|z
    · right; nlinarith
    · left; nlinarith

def branch (b : Bool) (z : ℝ) := if b then 1/(1+z) else z/(1+z)

theorem branch_bounds {z : ℝ} (h : 0 < z) (b : Bool) :
    0 < branch b z ∧ branch b z < 1 := by
  cases b <;> simp only [branch,Bool.false_eq_true,↓reduceIte]
  all_goals exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < 1+z)).mpr (by linarith)⟩

theorem step_aligned {N : Node} {c : Clock} {z : ℝ} {b : Bool}
    (h : N.aligned c (branch b z)) (hz : 0 < z) (h1 : z < 1) :
    (N.step b).aligned c z := by
  refine ⟨hz,h1,?_⟩
  obtain ⟨_,_,e⟩ := h
  have pos : 0 < 1+z := by linarith
  cases b <;> simp only [step,branch,Bool.false_eq_true,↓reduceIte,Ray.err_plus] at *
  · field_simp at e
    linarith
  · field_simp at e
    linarith

theorem det_error {N : Node} {c : Clock} (h : N.regular) :
    |N.L.len*N.R.err c - N.R.len*N.L.err c| = c.y := by
  unfold Ray.err Ray.len
  push_cast
  rcases h.2.2 with e|e
  · have z : (N.L.a : ℝ) * N.R.b = N.L.b * (N.R.a : ℝ) + 1 := by exact_mod_cast e
    rw [abs_eq c.pos.le]
    left
    linear_combination c.y*z
  · have z : (N.L.b : ℝ) * N.R.a = N.L.a * (N.R.b : ℝ) + 1 := by exact_mod_cast e
    rw [abs_eq c.pos.le]
    right
    linear_combination -c.y*z

theorem scale {N : Node} {c : Clock} {z : ℝ} (h : N.regular)
    (align : N.aligned c z) : (N.L.len + N.R.len*z) * |N.R.err c| = c.y := by
  have e := det_error (c:=c) h
  have a : N.L.err c = - (z*N.R.err c) := by linarith [align.2.2]
  rw [a,show (N.L.len : ℝ)*N.R.err c - N.R.len*(-(z*N.R.err c)) =
    (N.L.len + N.R.len*z)*N.R.err c by ring,abs_mul,abs_of_nonneg] at e
  · exact e
  · have := align.1
    positivity

theorem err_pos {N : Node} {c : Clock} {z : ℝ} (h : N.regular)
    (align : N.aligned c z) : 0 < |N.R.err c| := by
  by_contra! e
  have z0 := le_antisymm e (abs_nonneg _)
  have k := scale h align
  rw [z0,mul_zero] at k
  exact (ne_of_lt c.pos) k

theorem up {N : Node} {g : Palette} (u v : ℕ) (b : Bool) :
    (N.step b).lattice g u v ↔
      N.lattice g (u+v) (if b then u else v) := by
  cases b <;> simp only [lattice,step,Bool.false_eq_true,↓reduceIte,Ray.plus] <;> ring_nf

theorem up_len (N : Node) (u v : ℕ) (b : Bool) :
    (N.step b).ulen u v = N.ulen (u+v) (if b then u else v) := by
  cases b <;> simp only [ulen,step,Bool.false_eq_true,↓reduceIte, Ray.len_plus] <;> ring

end Node

end
end Balance
