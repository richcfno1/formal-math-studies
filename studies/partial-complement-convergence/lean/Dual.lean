import Slope

noncomputable section
namespace Dispersion
open Finset


def Dual (d e : Seq) :=
  (∀ x y, y < d x ↔ e y ≤ x) ∧ (∀ x y, d x * e y < (x+1)*(y+1))

variable {d e f : Seq} {i j : ℕ}

theorem Dual.flip (u : Dual d e) : Dual e d := by
  constructor
  · intro y x; have := u.1 x y; omega
  intro y x
  rw [mul_comm,mul_comm (y+1)]
  exact u.2 x y

theorem Dual.below (u : Dual d e) (a : i < e j) (x : ℕ) :
    (i+1)*d x < (x+1)*(j+1) := by
  rw [mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (u.2 x j)

theorem Dual.above (u : Dual d e) (a : j < d i) (x : ℕ) :
    (x+1)*(j+1) < (i+1)*(d x+1) := by
  have g := u.1 x (d x)
  have w : x+1 ≤ e (d x) := by omega
  exact lt_of_le_of_lt (by rw [mul_comm (x+1)]; exact Nat.mul_le_mul a w) (u.2 i (d x))

theorem twice (d : Seq) (i : ℕ) :
    ∑ k ∈ range i, (d k + d (i-1-k)) = 2*area d i := by
  rw [sum_add_distrib,sum_range_reflect d,two_mul,area]

theorem Dual.upper (u : Dual d e) (a : i < e j) : 2*area d i ≤ i*j := by
  rw [← twice]
  have q : i*j = ∑ _ ∈ range i, j := by simp
  rw [q]
  apply sum_le_sum
  intro x hx
  have g := mem_range.mp hx
  have t := u.below a x
  have b := u.below a (i-1-x)
  have r : (x+1)*(j+1)+(i-1-x+1)*(j+1) = (i+1)*(j+1) := by
    rw [← add_mul,show x+1+(i-1-x+1)=i+1 by omega]
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_left' (a := i+1)
  nlinarith

theorem Dual.lower (u : Dual d e) (a : j < d i) : i*j ≤ 2*area d i := by
  rw [← twice]
  have q : i*j = ∑ _ ∈ range i, j := by simp
  rw [q]
  apply sum_le_sum
  intro x hx
  have g := mem_range.mp hx
  have t := u.above a x
  have b := u.above a (i-1-x)
  have r : (x+1)*(j+1)+(i-1-x+1)*(j+1) = (i+1)*(j+1) := by
    rw [← add_mul,show x+1+(i-1-x+1)=i+1 by omega]
  have z : (i+1)*(j+1)<(i+1)*(d x+d (i-1-x)+2) := by nlinarith
  have := lt_of_mul_lt_mul_left' z
  omega

theorem Dual.step (u : Dual d e) : Step d e := by
  intro i j
  rw [area_succ]
  have q := u.1 i j
  rcases lt_or_ge i (e j) with a|a
  · have := u.upper a
    have b := u.flip.lower a
    rw [mul_comm j] at b
    omega
  have w : j < d i := q.mpr a
  have := u.lower w
  have b := u.flip.upper w
  rw [mul_comm j] at b
  omega

theorem Step.unique (u : Step d e) (v : Step d f) : e = f := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have a : area e j = area f j := sum_congr rfl (fun i hi => ih _ (mem_range.mp hi))
    have b (i : ℕ) : i < e j ↔ i < f j := by rw [u i j,v i j,a]
    have := b (e j)
    have := b (f j)
    omega

theorem Dual.regular (u : Dual d e) : R (integrate d) := by
  have m : StrictMono (integrate d) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [integrate,integrate,area_succ]
    omega
  refine ⟨by simp [integrate,area],m,Set.infinite_of_forall_exists_gt ?_⟩
  intro n
  let i := e n
  have v : n < d i := (u.1 i n).mpr le_rfl
  refine ⟨integrate d (i+1)-1,⟨?_,?_⟩,?_⟩
  · rw [integrate]; omega
  · rintro ⟨k,h⟩
    have g : 0 < integrate d (i+1) := by rw [integrate]; omega
    have t : k < i+1 := m.lt_iff_lt.mp (by omega)
    have w := m.monotone (show k ≤ i by omega)
    rw [h,integrate,integrate,area_succ] at w
    omega
  rw [integrate,area_succ]
  omega

theorem Dual.transpose (u : Dual d e) : T (integrate d) = integrate e := by
  have t := u.regular.crossing
  rw [gap_integral] at t
  rw [← recover _ u.regular.transpose,t.unique u.step]

end Dispersion
