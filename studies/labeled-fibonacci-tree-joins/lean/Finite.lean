import Order

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def dual (p : Point) : ℝ := p.1+p.2*(1-φ)

theorem dual_L (p : Point) : dual (L p)=(1-φ)*dual p-(2-φ) := by
  simp only [dual,L,Int.cast_sub,Int.cast_one,Int.cast_add]
  linear_combination -p.2*goldenRatio_sq

theorem dual_R (p : Point) : dual (R p)=(2-φ)*dual p := by
  simp only [dual,R,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -p.2*goldenRatio_sq

variable {B : ℝ}

theorem invariant (d : Bool) (h : 1 ≤ B) (a : |dual p| ≤ B) :
    |dual (down d p)| ≤ B := by
  obtain ⟨b,c⟩ := abs_le.mp a
  have e := goldenRatio_lt_two
  have f := one_lt_goldenRatio
  cases d
  · rw [down,dual_L,abs_le]
    constructor <;> nlinarith
  · rw [down,dual_R,abs_le]
    constructor <;> nlinarith

theorem dual_bound (h : Path x p) (b : 1 ≤ B) (a : |dual p| ≤ B) :
    |dual x| ≤ B := by
  induction h with
  | root => exact a
  | more d _ ih =>
    apply ih
    simpa only [down_up] using invariant d b a

theorem primary_bound (h : Path x p) (b : cap ≤ B) (a : |val x| ≤ B) :
    |val p| ≤ B := by
  have e : 0 < cap := by unfold cap;linarith [small]
  obtain ⟨u,v⟩ := abs_le.mp a
  rw [abs_le]
  constructor
  · by_cases w : val p ≤ 0
    · exact u.trans (left_bound h w)
    · linarith
  · by_cases w : cap ≤ val p
    · exact (right_bound h w).trans v
    · linarith

theorem box_bound (a : |val p| ≤ B) (c : |dual p| ≤ B) :
    |(p.1:ℝ)| ≤ 3*B ∧ |(p.2:ℝ)| ≤ B := by
  rw [abs_le,val] at a
  rw [abs_le,dual] at c
  have g := goldenRatio_lt_two
  have f := small
  have b : 0 ≤ B := by linarith
  have u : -(B) ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ B := by
    constructor <;> nlinarith [a.1,a.2,c.1,c.2]
  refine ⟨?_,abs_le.mpr u⟩
  rw [abs_le]
  constructor <;> nlinarith [u.1,u.2,a.1,a.2]

theorem intervals (x z : Point) : Set.Finite {p | Sub x p ∧ Sub p z} := by
  let B := 1+cap+|val x|+|dual z|
  have hc : 0 < cap := by unfold cap;linarith [small]
  have b : 1 ≤ B := by unfold B; linarith [abs_nonneg (val x),abs_nonneg (dual z)]
  obtain ⟨n,hn⟩ := exists_nat_gt (3*B)
  let s := Set.Icc (-(n:ℤ)) n
  have fs : s.Finite := Set.finite_Icc _ _
  apply (fs.prod fs).subset
  intro p hp
  obtain ⟨a,c⟩ := hp
  rw [correspondence] at a c
  have e := primary_bound (B:=B) a
    (by unfold B;linarith [abs_nonneg (val x),abs_nonneg (dual z)])
    (by unfold B;linarith [abs_nonneg (dual z)])
  have f := dual_bound c b (by unfold B;linarith [abs_nonneg (val x)])
  obtain ⟨u,v⟩ := box_bound e f
  have near (k : ℤ) (t : |(k:ℝ)| ≤ n) : k ∈ s := by
    rw [abs_le] at t
    exact_mod_cast t
  exact ⟨near _ (by linarith),near _ (by linarith)⟩

end
end FibTrees
