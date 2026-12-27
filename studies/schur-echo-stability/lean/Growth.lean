import Diagonal

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

theorem masses_equal (R : ℕ → ℝ) (n : ℕ) :
    mass (Q R n) n = mass (P R n) n := by
  unfold mass
  rw [← sum_range_reflect (P R n)]
  exact sum_congr rfl fun i hi =>
    (reversed R (show (n+1-1-i)+i = n by have := mem_range.mp hi; omega)).symm

theorem advance (R : ℕ → ℝ) (n : ℕ) :
    mass (P R (n+1)) (n+1) = (1 + R n) * mass (P R n) n := by
  have hu : mass (up (P R n)) (n+1) = mass (P R n) n := by
    unfold mass
    rw [sum_range_succ']
    simp [up]
  have hv : mass (Q R n) (n+1) = mass (P R n) n := by
    rw [← masses_equal R n]
    unfold mass
    rw [sum_range_succ _ (n+1),(support R (Nat.lt_succ_self n)).2,add_zero]
  unfold mass
  simp only [stepP,sum_add_distrib,← mul_sum]
  change mass (up (P R n)) (n+1) + R n * mass (Q R n) (n+1) = _
  rw [hu,hv,add_mul,one_mul]
  rfl

theorem positive_mass (hr : Caps R n) : 0 < mass (P R n) n := by
  induction n with
  | zero => simp [mass,leading]
  | succ n ih =>
    rw [advance]
    exact mul_pos (by linarith [(hr n (by omega)).1]) (ih (prefix_caps hr (Nat.le_succ n)))

theorem concentration (hr : Caps R (n+1)) (i : ℕ) :
    (1 + R 0)*P R (n+1) i ≤ mass (P R (n+1)) (n+1) := by
  induction n generalizing i with
  | zero =>
    rw [advance,show mass (P R 0) 0 = 1 by simp [mass,leading]]
    apply mul_le_mul_of_nonneg_left _ (by linarith [(hr 0 (by omega)).1])
    rcases (show i = 0 ∨ i = 1 ∨ 1 < i by omega) with rfl|rfl|h
    · rw [constantTerm]; exact (hr 0 (by omega)).2.le
    · rw [leading]
    · rw [(support R h).1]; norm_num
  | succ n ih =>
    have hh := prefix_caps hr (Nat.le_succ (n+1))
    have hp := ih hh
    have hu : (1 + R 0)*up (P R (n+1)) i ≤ mass (P R (n+1)) (n+1) := by
      cases i with
      | zero => rw [up,mul_zero]; exact (positive_mass hh).le
      | succ i => exact hp i
    have hv : (1 + R 0)*Q R (n+1) i ≤ mass (P R (n+1)) (n+1) := by
      by_cases hi : i ≤ n+1
      · rw [← reversed R (show (n+1-i)+i = n+1 by omega)]
        exact hp _
      · rw [(support R (by omega : n+1 < i)).2,mul_zero]
        exact (positive_mass hh).le
    rw [advance,stepP]
    linarith only [hu,mul_le_mul_of_nonneg_left hv (hr (n+1) (by omega)).1.le]

def gain (R : ℕ → ℝ) (n : ℕ) :=
  mass (P R n) n * mass (P R (n+1)) (n+1) / D R n

theorem envelope (hr : Caps R (n+1)) :
    R 0 / (1+R 0) * gain R n ≤ cost R flat n ∧ cost R flat n ≤ gain R n := by
  have hh := prefix_caps hr (Nat.le_succ n)
  have hd := cap_pos hh
  have hm : 0 < 1+R 0 := by linarith [(hr 0 (by omega)).1]
  unfold gain cost
  rw [flat_identity,← mul_div_assoc]
  nth_rw 1 2 [← masses_equal R n]
  unfold mass
  rw [sum_mul,mul_sum]
  constructor
  · apply div_le_div_of_nonneg_right _ hd.le
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (coeff_nonneg (fun j hj => (hh j hj).1.le) i).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    have hi := concentration hr i
    unfold mass at hi
    linarith only [hi]
  · apply div_le_div_of_nonneg_right _ hd.le
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (coeff_nonneg (fun j hj => (hr j hj).1.le) i).1)
      (coeff_nonneg (fun j hj => (hh j hj).1.le) i).2


def odds (x : ℝ) := (1+x)/(1-x)

theorem gain_product (hr : Caps R (n+1)) :
    gain R n = (1+R n) * ∏ j ∈ range n, odds (R j) := by
  have hp : mass (P R n) n ^ 2 / D R n = ∏ j ∈ range n, odds (R j) := by
    induction n with
    | zero => simp [mass,leading,D]
    | succ n ih =>
      have hh := prefix_caps hr (Nat.le_succ (n+1))
      obtain ⟨h0,h1⟩ := hr n (by omega)
      have hd := cap_pos (prefix_caps hh (Nat.le_succ n))
      have hn : 1 - R n ≠ 0 := by linarith
      have hn' : 1 - R n ^ 2 ≠ 0 := by nlinarith
      rw [advance,D,prod_range_succ,← ih hh,odds]
      field_simp
      ring
  rw [gain,advance,← hp]
  ring

theorem exponential {r : ℝ} (hr : 0 < r) (hu : r < 1) (n : ℕ) :
    r * odds r ^ n ≤ cost (fun _ => r) flat n ∧
    cost (fun _ => r) flat n ≤ (1+r) * odds r ^ n := by
  have hh : Caps (fun _ => r) (n+1) := fun _ _ => ⟨hr,hu⟩
  have hg := envelope hh
  rw [gain_product hh,prod_const,card_range] at hg
  have he : r/(1+r) * ((1+r)*odds r^n) = r * odds r ^ n := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rwa [he] at hg

end Echo
