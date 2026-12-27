import Identities

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

theorem count_formula (i : V) (T : Finset V) (r : Equiv.Perm V) :
    count i T r = ∑ j, earlier i j r * hit j T := by
  simp [count, hit]

theorem payoff_formula {s : Search V} (hs : Prob s) {i : V} {p : ℝ}
    {q : Law (Finset V)} (hq : Attack i p q) :
    payoff s i q = 1 - p * rank s i + q (fun T => s (rebate i T)) := by
  have c : ∀ T, s (count i T) = ∑ j, s (earlier i j) * hit j T := by
    intro T
    rw [show count i T = fun r => ∑ j, hit j T * earlier i j r by
      funext r; simp only [count_formula, mul_comm]]
    rw [expect_sum s univ (fun j r => hit j T * earlier i j r)]
    exact sum_congr rfl fun j _ => (expect_mul s (hit j T) (earlier i j)).trans (mul_comm _ _)
  have d : q (fun T => s (count i T)) = p * rank s i := by
    simp_rw [c]
    rw [expect_sum q univ (fun j T => s (earlier i j) * hit j T), rank, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [expect_mul]
    by_cases h : j = i
    · subst j
      rw [show earlier i i = 0 by funext r; simp [earlier], map_zero]
      ring
    rw [hq.2 j h, mul_comm]
  have e : ∀ T, s (rebate i T) = s (win i T) - 1 + s (count i T) := by
    intro T
    change s (win i T - (fun _ => 1) + count i T) = _
    rw [map_add, map_sub, hs.mass]
  simp_rw [e]
  change _ = 1 - p * rank s i +
    q ((fun T => s (win i T)) - (fun _ => 1) + fun T => s (count i T))
  rw [map_add, map_sub, hq.1.mass, d, payoff]
  ring

omit [Fintype V] in
theorem singleton_rebate (i j : V) : rebate i {j} = 0 := by
  funext r
  simp only [rebate, win, count, sum_singleton, earlier, Pi.zero_apply]
  split <;> norm_num

omit [Fintype V] in
theorem pair_rebate (i j k : V) : rebate i {j,k} = last i j k := by
  by_cases h : j = k
  · subst k
    simp [singleton_rebate, show last i j j = 0 by funext r; simp [last, off]]
  funext r
  simp only [rebate, win, count, sum_insert (notMem_singleton.mpr h),
    sum_singleton, last, earlier, off, h, ↓reduceIte]
  split_ifs <;> norm_num at *

theorem factorial (x : V → ℝ) (h : ∀ i, x i * x i = x i) :
    ∑ j, ∑ k, off j k * x j * x k = (∑ j, x j) * ((∑ j, x j) - 1) := by
  have a (j k : V) : off j k * x j * x k = x j * x k - (if j = k then x j else 0) := by
    by_cases e : j = k
    · simp [e, h, off]
    simp [off, e]
  simp only [a, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, ← sum_mul]
  ring

def flags (i : V) (T : Finset V) : ℝ := ∑ j, off i j * hit j T

theorem flags_expectation {p : ℝ} {i : V} {q : Law (Finset V)} (hq : Attack i p q) :
    q (flags i) = m V * p := by
  unfold flags
  rw [expect_sum q univ (fun j T => off i j * hit j T), ← off_sum i, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [expect_mul]
  by_cases h : j = i
  · simp [off, h]
  rw [hq.2 j h]

theorem flags_pair (i : V) (T : Finset V) :
    ∑ j, ∑ k, hit j T * hit k T * tri i j k = flags i T * (flags i T - 1) := by
  unfold flags
  rw [← factorial (fun j => off i j * hit j T) (by
    intro j; unfold off hit; split_ifs <;> norm_num)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by unfold tri; ring

theorem count_pair (i : V) (T : Finset V) (r : Equiv.Perm V) :
    ∑ j, ∑ k, hit j T * hit k T * last i j k r = count i T r * (count i T r - 1) := by
  rw [count_formula, ← factorial (fun j => earlier i j r * hit j T) (by
    intro j; unfold earlier hit; split_ifs <;> norm_num)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by unfold last; ring

end Rescue
