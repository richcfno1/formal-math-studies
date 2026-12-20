import Binomial

open Finset
namespace Zigzag
noncomputable section

def upN (n i : ℕ) : ℝ :=
  ((a i:ℝ)+1) * X n i * ((b i:ℝ)+1) * Y n i
def dnN (n i : ℕ) : ℝ :=
  ((a i:ℝ) - X n i) * (a i - (X n i:ℝ) - 1) *
  ((b i:ℝ) - Y n i) * (b i - (Y n i:ℝ) - 1)

theorem current {n : ℕ} (hn : 5 ≤ n) (i : ℕ) :
    W n i * upN n i = W n (i+2) * dnN n (i+2) := by
  by_cases h : n%2 = i%2
  · rw [W_form hn h,W_form hn (show n%2 = (i+2)%2 by omega)]
    unfold dnN upN
    rw [X_step,Y_step,show a (i+2) = a i + 1 by unfold a; omega,
      show b (i+2) = b i + 1 by unfold b; omega]
    push_cast
    calc
      _ = 2 * (C (a i) (X n i) * (a i+1) * X n i) *
          (C (b i) (Y n i) * (b i+1) * Y n i) := by ring
      _ = _ := by rw [C_step,C_step]; ring
  · have h1 : W n i = 0 := by by_contra H; exact h (support H).2.2
    have h2 : W n (i+2) = 0 := by
      by_contra H
      have := (support H).2.2
      omega
    rw [h1,h2,zero_mul,zero_mul]

def s (n i : ℕ) : ℝ := (2 * (i:ℝ) - n)/n
def t (n : ℕ) : ℝ := 1/(n:ℝ)
def r (n : ℕ) : ℝ := ↑(n%2)

def up (x y z : ℝ) : ℝ :=
  (1+x+4*y+2*z*y)*(1-x+4*z*y)*(1+x+4*y-2*z*y)*(1-x-4*z*y)/16

def dn (x y z : ℝ) : ℝ :=
  (x-z*y)*(x-z*y-2*y)*(x+z*y)*(x+z*y-2*y)

theorem s_bounds {n i : ℕ} (h : W n i ≠ 0) :
    0 ≤ s n i ∧ s n i ≤ 1 := by
  have H := support h
  have h1 : (i:ℝ) ≤ n := by exact_mod_cast H.1
  have h2 : (n:ℝ) ≤ 2*i := by exact_mod_cast H.2.1
  constructor
  · exact div_nonneg (sub_nonneg.mpr h2) (by positivity)
  · by_cases h0 : n = 0
    · simp [s,h0]
    · rw [s,div_le_iff₀ (by positivity : (0:ℝ) < n)]
      linarith

theorem t_pos {n : ℕ} (hn : 5 ≤ n) : 0 < t n := by
  unfold t
  positivity

theorem t_le {n : ℕ} (hn : 5 ≤ n) : t n ≤ 1 :=
  div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))

theorem r_mem (n : ℕ) : 0 ≤ r n ∧ r n ≤ 1 :=
  ⟨Nat.cast_nonneg _,by unfold r; exact_mod_cast (show n%2 ≤ 1 by omega)⟩

theorem s_next (n i : ℕ) : s n (i+2) = s n i + 4*t n := by
  unfold s t
  push_cast
  ring

end
end Zigzag
