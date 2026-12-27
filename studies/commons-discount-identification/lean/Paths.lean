import Shadows

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

/-- A fixed individual opportunity vector b leaves residual b - x. -/
def Inside (b x : J → ℝ) : Prop := Positive x ∧ Positive (b - x)

def Legal (b : J → ℝ) (y : ℕ → J → ℝ) : Prop := ∀ t, Inside b (y t)

def repeatShare (x : J → ℝ) : ℕ → J → ℝ := fun _ => x

def logs (u : J → ℝ) : J → ℝ := fun j => Real.log (u j)

/-- u is the initial log stock, g the additive log productivity. -/
def path (A : Tech J) (g u b : J → ℝ) (y : ℕ → J → ℝ) : ℕ → J → ℝ
  | 0 => u
  | n+1 => g + forward A (path A g u b y n + logs (b - y n))

def reward (A : Tech J) (g u b c : J → ℝ) (y : ℕ → J → ℝ) (t : ℕ) :=
  pair c (path A g u b y t + logs (y t))

def prefixValue (A : Tech J) (g u b c : J → ℝ) (d : ℝ) (y : ℕ → J → ℝ) (n : ℕ) :=
  ∑ t ∈ range n, d^t * reward A g u b c y t

def Beats (A : Tech J) (g u b c : J → ℝ) (d : ℝ) (x y : ℕ → J → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
    prefixValue A g u b c d y n + ε ≤ prefixValue A g u b c d x n

def Optimal (A : Tech J) (g b c : J → ℝ) (d : ℝ) (x : J → ℝ) : Prop :=
  ∀ u y, Legal b y → ¬ Beats A g u b c d y (repeatShare x)

def Euler (b c q x : J → ℝ) : Prop :=
  ∀ j, (q j - c j) * x j = c j * (b j - x j)

def relative (x y : J → ℝ) : J → ℝ := fun j => y j / x j - 1

/-- Evolution after replacing each log-residual difference by its tangent. -/
def tangent (A : Tech J) (b x : J → ℝ) (y : ℕ → J → ℝ) : ℕ → J → ℝ
  | 0 => 0
  | n+1 => forward A (tangent A b x y n + relative (b-x) (b-y n))

variable {g u b x z : J → ℝ} {y : ℕ → J → ℝ}

theorem beats_asymmetric {w : ℕ → J → ℝ}
    (h : Beats A g u b c d w y) : ¬ Beats A g u b c d y w := by
  rintro ⟨ε,he,hh⟩
  obtain ⟨δ,hd,hg⟩ := h
  obtain ⟨n,h₁,h₂⟩ := (hh.and hg).exists
  linarith

omit [Fintype J] in
theorem log_upper (hx : Positive x) (hz : Positive z) : logs z - logs x ≤ relative x z := by
  intro j
  change Real.log (z j) - Real.log (x j) ≤ z j / x j - 1
  rw [← Real.log_div (hz j).ne' (hx j).ne']
  exact Real.log_le_sub_one_of_pos (div_pos (hz j) (hx j))

omit [Fintype J] in
theorem log_strict (hx : Positive x) (hz : Positive z) {j : J} (hne : z j ≠ x j) :
    logs z j - logs x j < relative x z j := by
  unfold logs relative
  rw [← Real.log_div (hz j).ne' (hx j).ne']
  exact Real.log_lt_sub_one_of_pos (div_pos (hz j) (hx j))
    (mt (div_eq_one_iff_eq (hx j).ne').mp hne)

theorem diff_forward (A : Tech J) (v w : J → ℝ) :
    forward A v - forward A w = forward A (v-w) := by
  ext k
  simp [forward, mul_sub, sum_sub_distrib]

theorem path_upper (hA : Interior A) (hx : Inside b x) (hy : Legal b y)
    (g u : J → ℝ) (t : ℕ) :
    path A g u b y t - path A g u b (repeatShare x) t ≤ tangent A b x y t := by
  induction t with
  | zero => simp [path, tangent]
  | succ t ih =>
    rw [path, path, add_sub_add_left_eq_sub, diff_forward, tangent,
      add_sub_add_comm]
    exact forward_mono hA (add_le_add ih (log_upper hx.2 (hy t).2))

end Commons
