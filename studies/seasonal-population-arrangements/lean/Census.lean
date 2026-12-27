import Potential

/-!
# Accumulated response along an entire cycle

Observations are counted at ages 0,...,g(i)-1 after the preceding pulse.
A telescoping equation relates every observable to the post-pulse vector.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def census (r : ℝ) (g : ZMod m → ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ k ∈ range (g i), f (r^k * pulse r g (i+1))

def moment (r : ℝ) (g : ZMod m → ℕ) : ℝ := census r g (fun z => z^2)

def reciprocal (r A : ℝ) (g : ZMod m → ℕ) (p : ℕ) : ℝ :=
  census r g (fun z => (1/stock A z)^p)

def reward (r A t : ℝ) (g : ZMod m → ℕ) : ℝ :=
  census r g (fun z => stock A (t*z))

def mean (r A : ℝ) (g : ZMod m → ℕ) : ℝ :=
  reward r A 1 g / (∑ i, g i : ℕ)

theorem census_const (hg : Timing g n) (r x : ℝ) :
    census r g (fun _ => x)=n*x := by
  simp [census,← sum_mul,← Nat.cast_sum,hg.2]

theorem census_add (r : ℝ) (g : ZMod m → ℕ) (f d : ℝ → ℝ) :
    census r g (fun z => f z + d z) = census r g f + census r g d := by
  simp only [census,sum_add_distrib]

theorem census_sub (r : ℝ) (g : ZMod m → ℕ) (f d : ℝ → ℝ) :
    census r g (fun z => f z - d z) = census r g f - census r g d := by
  simp only [census,sum_sub_distrib]

theorem census_mul (r : ℝ) (g : ZMod m → ℕ) (a : ℝ) (f : ℝ → ℝ) :
    census r g (fun z => a*f z) = a*census r g f := by
  simp only [census,mul_sum]

theorem census_step (hr : Rate r) (hg : Timing g n) (f : ℝ → ℝ) :
    census r g f - census r g (fun z => f (r*z)) =
      ∑ i, (f (pulse r g i) - f (pulse r g i-1)) := by
  have he (i) : ∑ k ∈ range (g i), (f (r^k * pulse r g (i+1)) -
      f (r*(r^k * pulse r g (i+1)))) = f (pulse r g (i+1)) - f (pulse r g i-1) := by
    have he := sum_range_sub' (fun k => f (r^k * pulse r g (i+1))) (g i)
    have h₁ : r^(g i) * pulse r g (i+1) = pulse r g i - 1 := by
      linarith [pulse_orbit hr hg i]
    simp only [h₁,pow_zero,one_mul,pow_succ',mul_assoc] at he
    exact he
  rw [← census_sub,census]
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,rotate_sum (fun i => f (pulse r g i))]

theorem linear_law (hr : Rate r) (hg : Timing g n) :
    (1-r)*census r g (fun z => z) = m := by
  have he := census_step hr hg (fun z => z)
  rw [census_mul] at he
  simp only [sub_sub_cancel,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at he
  linarith

theorem moment_law (hr : Rate r) (hg : Timing g n) :
    (1-r^2)*moment r g = 2*visits r g - m := by
  have he := census_step hr hg (fun z => z^2)
  simp_rw [mul_pow] at he
  have hi (z : ℝ) : z^2-(z-1)^2=2*z-1 := by ring
  simp_rw [hi] at he
  rw [census_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at he
  unfold moment visits
  linarith

theorem reciprocal_one (ha : Level r A) (hg : Timing g n) :
    reciprocal r A g 1=n*A-m/(1-r) := by
  have he := linear_law ha.1 hg
  simp only [reciprocal,stock,one_div_one_div,pow_one]
  rw [census_sub,census_const hg,← he,mul_div_cancel_left₀ _ (sub_pos.mpr ha.1.2).ne']

theorem reciprocal_two (ha : Level r A) (hg : Timing g n) :
    reciprocal r A g 2=n*A^2-2*A*(m/(1-r))+moment r g := by
  have he := linear_law ha.1 hg
  have hi (z : ℝ) : (A-z)^2=A^2-2*A*z+z^2 := by ring
  simp only [reciprocal,stock,one_div_one_div,hi]
  rw [census_add,census_sub,census_const hg,census_mul,← he,
    mul_div_cancel_left₀ _ (sub_pos.mpr ha.1.2).ne']
  rfl

theorem reward_step (hr : Rate r) (hg : Timing g n) (A t : ℝ) :
    reward r A t g - reward r A (r*t) g = income r A t g := by
  have he := census_step hr hg (fun z => stock A (t*z))
  simp_rw [← mul_assoc,mul_comm t r] at he
  exact he

theorem total_mean (hg : Timing g n) (r A : ℝ) :
    n * mean r A g = reward r A 1 g := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast length_pos hg
  rw [mean,hg.2,mul_div_cancel₀ _ hn.ne']

end
end Season
