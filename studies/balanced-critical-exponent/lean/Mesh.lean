import Rays

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Copy
variable {g : Palette} {c : Clock} {i p r : ℕ}

theorem spread (h : Copy g c i p r) {j k : ℕ} (hj : j ≤ r) (hk : k ≤ r) :
    |c.phase (i+j) - c.phase (i+k)| + |(p : ℝ) - c.da i p*c.y| < c.y := by
  have z := h.phase_shift j hj
  have w := h.phase_shift k hk
  have := c.phase_bounds (i+j)
  have := c.phase_bounds (i+k)
  have := c.phase_bounds (i+p+j)
  have := c.phase_bounds (i+p+k)
  rcases le_total (c.phase (i+k)) (c.phase (i+j)) with s|s
  · rw [abs_of_nonneg (sub_nonneg.mpr s),← lt_sub_iff_add_lt',abs_lt]
    constructor <;> linarith
  rw [abs_of_nonpos (sub_nonpos.mpr s)]
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith

/-- A short column whose error fits inside the excluded arc acts without
wrapping anywhere on this match. -/
theorem unwrap (h : Copy g c i p r) (v : Ray) {j : ℕ} (hj : j+v.len ≤ r)
    (small : |v.err c| ≤ |(p : ℝ) - c.da i p*c.y|) :
    c.phase (i+(j+v.len)) = c.phase (i+j) + v.err c := by
  have w := h.spread hj (show j ≤ r by omega)
  rw [← Nat.add_assoc,c.phase_add] at w ⊢
  rw [add_sub_cancel_left] at w
  unfold Ray.err at small ⊢
  have z : c.da (i+j) v.len = v.a := by
    obtain ⟨l,u⟩ := abs_le.mp small
    rcases lt_trichotomy (c.da (i+j) v.len) v.a with e|e|e
    · have k : (c.da (i+j) v.len : ℝ)+1 ≤ v.a := by exact_mod_cast e
      linarith [mul_le_mul_of_nonneg_right k c.pos.le,
        le_abs_self ((v.len : ℝ) - c.da (i+j) v.len*c.y)]
    · exact e
    · have k : (v.a : ℝ)+1 ≤ c.da (i+j) v.len := by exact_mod_cast e
      linarith [mul_le_mul_of_nonneg_right k c.pos.le,
        neg_le_abs ((v.len : ℝ) - c.da (i+j) v.len*c.y)]
  rw [z]

theorem mesh (h : Copy g c i p r) {N : Node} {t : ℝ} (reg : N.regular)
    (al : N.aligned c t) (length : N.L.len+N.R.len ≤ r+1) :
    |(p : ℝ) - c.da i p*c.y| < |N.R.err c| := by
  by_contra! far
  have e := al.2.2
  have f := Node.err_pos reg al
  have low : |N.L.err c| ≤ |N.R.err c| := by
    rw [show N.L.err c = -(t*N.R.err c) by linarith,abs_neg,abs_mul,abs_of_pos al.1]
    nlinarith [al.2.1]
  obtain ⟨j,hj,w⟩ := (range (r+1)).exists_min_image
    (fun j => c.phase (i+j)*N.R.err c) (by simp)
  rw [mem_range] at hj
  have nz : 0 < (N.R.err c)^2 := sq_pos_of_ne_zero (abs_pos.mp f)
  rcases le_or_gt (j+N.L.len) r with b|b
  · specialize w (j+N.L.len) (mem_range.mpr (Nat.lt_succ_of_le b))
    rw [h.unwrap _ b (low.trans far)] at w
    have z := mul_pos al.1 nz
    linarith [congrArg (· * N.R.err c) e]
  · have jR : N.R.len ≤ j := by omega
    specialize w (j-N.R.len) (mem_range.mpr (by omega))
    have u := h.unwrap N.R (show j-N.R.len+N.R.len ≤ r by omega) far
    rw [Nat.sub_add_cancel jR] at u
    rw [u] at w
    nlinarith
end Copy

namespace Node

theorem integer_basis {N : Node} (h : N.regular) (a b : ℕ) :
    ∃ u v : ℤ, (a : ℤ) = u*N.L.a + v*N.R.a ∧
      (b : ℤ) = u*N.L.b + v*N.R.b := by
  rcases h.2.2 with e|e
  · have z : (N.L.a : ℤ) * N.R.b = N.L.b * (N.R.a : ℤ) + 1 := by exact_mod_cast e
    refine ⟨a*(N.R.b : ℤ) - b*(N.R.a : ℤ), b*(N.L.a : ℤ)-a*(N.L.b : ℤ),?_,?_⟩
    · linear_combination -(a : ℤ)*z
    · linear_combination -(b : ℤ)*z
  · have z : (N.L.b : ℤ) * N.R.a = N.L.a * (N.R.b : ℤ) + 1 := by exact_mod_cast e
    refine ⟨b*(N.R.a : ℤ) - a*(N.R.b : ℤ), a*(N.L.b : ℤ)-b*(N.L.a : ℤ),?_,?_⟩
    · linear_combination -(a : ℤ)*z
    · linear_combination -(b : ℤ)*z

theorem coords {N : Node} {c : Clock} {g : Palette} {z : ℝ} (reg : N.regular)
    (al : N.aligned c z) {i p : ℕ} (hp : 0 < p) (ha : g.a ∣ c.da i p)
    (hb : g.M ∣ c.db i p) (w : |(p : ℝ) - c.da i p*c.y| < |N.R.err c|) :
    ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧ N.lattice g u v ∧ |(u : ℝ)*z - v| < 1 ∧
      N.ulen u v = p := by
  obtain ⟨u,v,a,b⟩ := integer_basis reg (c.da i p) (c.db i p)
  have pz : (p : ℤ) = u*N.L.len + v*N.R.len := by
    have e : (p : ℤ) = c.da i p + (c.db i p : ℤ) := by exact_mod_cast (c.da_db i p).symm
    rw [e,a,b]
    unfold Ray.len
    push_cast
    ring
  have e : |(u : ℝ)*z-v| < 1 := by
    have pa : (c.da i p : ℝ) = (u : ℝ)*N.L.a + (v : ℝ)*N.R.a := by exact_mod_cast a
    have pr : (p : ℝ) = (u : ℝ)*N.L.len + (v : ℝ)*N.R.len := by exact_mod_cast pz
    have id : (p : ℝ) - c.da i p*c.y = -((u : ℝ)*z-v)*N.R.err c := by
      have l := al.2.2
      unfold Ray.err at l ⊢
      linear_combination pr - c.y*pa + (u : ℝ)*l
    rw [id,abs_mul,abs_neg] at w
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (err_pos reg al).le
  have u0 : 0 < u := by
    by_contra! bad
    have vz : v ≤ 0 := by
      by_contra! ev
      have k : (1 : ℝ) ≤ v := by exact_mod_cast ev
      have m : (u : ℝ) ≤ 0 := by exact_mod_cast bad
      linarith [(abs_lt.mp e).1,mul_nonpos_of_nonpos_of_nonneg m al.1.le]
    have := mul_nonpos_of_nonpos_of_nonneg bad (Int.natCast_nonneg N.L.len)
    have := mul_nonpos_of_nonpos_of_nonneg vz (Int.natCast_nonneg N.R.len)
    omega
  have u' : 0 < (u : ℝ) := by exact_mod_cast u0
  have v0 : 0 ≤ v := by
    by_contra! bad
    have k : (v : ℝ) ≤ -1 := by exact_mod_cast (show v ≤ -1 by omega)
    linarith [(abs_lt.mp e).2,mul_pos u' al.1]
  have v1 : v ≤ u := by
    by_contra! bad
    have k : (u : ℝ)+1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
    nlinarith [(abs_lt.mp e).1,al.2.1]
  lift u to ℕ using u0.le
  lift v to ℕ using v0
  have z1 : c.da i p = u*N.L.a + v*N.R.a := by exact_mod_cast a
  have z2 : c.db i p = u*N.L.b + v*N.R.b := by exact_mod_cast b
  rw [z1] at ha
  rw [z2] at hb
  refine ⟨u,v,by omega,by omega,⟨ha,hb⟩,?_,?_⟩
  · exact_mod_cast e
  · unfold ulen
    exact_mod_cast pz.symm
end Node

end
end Balance
