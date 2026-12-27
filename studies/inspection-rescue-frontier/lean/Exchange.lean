import Baseline

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {p : ℝ} {i j k a b : V}

def couple (j k : V) : Law (Finset V) := atom {j,k} - atom {j} - atom {k}

def shift (i j k a b : V) (p : ℝ) : Law (Finset V) :=
  base i p + step V p • (couple j k - couple a b)

omit [Fintype V] in
theorem couple_hit (h : j ≠ k) (l : V) : couple j k (hit l) = 0 := by
  by_cases x : l = j
  · subst l; simp [couple, atom, hit, h]
  simp [couple, atom, hit, x]

theorem cost_bound (hp : Interior V p) (x : Valid i j k) (y : Valid i a b)
    (f : Finset V → ℝ) (hf : ∀ T, 0 ≤ f T) :
    step V p * (f {j} + f {k} + f {a,b}) ≤ base i p f := by
  have nn (r t : V) : 0 ≤ off r t := by unfold off; split <;> norm_num
  have hn (r t : V) : 0 ≤ tri i r t * f {r,t} :=
    mul_nonneg (mul_nonneg (mul_nonneg (nn i r) (nn i t)) (nn r t)) (hf _)
  have ub (r : V) (e : i ≠ r) :
      f {r} ≤ ∑ l, off i l * f {l} := by
    simpa [show off i r = 1 by simp [off, e]] using
      single_le_sum (f := fun l => off i l * f {l})
        (fun l _ => mul_nonneg (nn i l) (hf _)) (mem_univ r)
  have ab : f {a,b} ≤ ∑ r, ∑ t, tri i r t * f {r,t} := by
    rw [← one_mul (f {a,b}), ← tri_eq i a b y]
    exact (single_le_sum (f := fun t => tri i a t * f {a,t})
      (fun t _ => hn a t) (mem_univ b)).trans
      (single_le_sum (f := fun r => ∑ t, tri i r t * f {r,t})
        (fun r _ => sum_nonneg fun t _ => hn r t) (mem_univ a))
  have z := weights hp
  have d : step V p ≤ single V p / 2 := min_le_left _ _
  have e : step V p ≤ double V p := min_le_right _ _
  rw [base_apply, mul_add]
  refine add_le_add ?_ (mul_le_mul e ab (hf _) z.2.1.le)
  calc
    _ ≤ single V p / 2 * (f {j} + f {k}) :=
      mul_le_mul_of_nonneg_right d (add_nonneg (hf _) (hf _))
    _ ≤ _ := by
      have l := mul_le_mul_of_nonneg_left (add_le_add (ub j x.1) (ub k x.2.1)) z.1.le
      linarith

theorem shift_attack (hp : Interior V p) (x : Valid i j k) (y : Valid i a b) :
    Attack i p (shift i j k a b p) := by
  have h := base_attack hp i
  refine ⟨⟨?_, fun f hf => ?_⟩, fun l hl => ?_⟩
  · simp [shift, h.1.mass, couple, atom]
  · simp only [shift, couple, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, show ∀ T, atom T f = f T by intro T; rfl]
    have g := mul_nonneg (weights hp).2.2.1.le
      (add_nonneg (hf {j,k}) (add_nonneg (hf {a}) (hf {b})))
    linarith [cost_bound hp x y f hf]
  · simp [shift, h.2 l hl, couple_hit x.2.2, couple_hit y.2.2]

theorem shift_pay {s : Search V} (hs : Prob s) (hp : Interior V p)
    (x : Valid i j k) (y : Valid i a b) :
    payoff s i (shift i j k a b p) =
      payoff s i (base i p) + step V p * (s (last i j k) - s (last i a b)) := by
  rw [payoff_formula hs (shift_attack hp x y), payoff_formula hs (base_attack hp i)]
  simp [shift, couple, atom, singleton_rebate, pair_rebate, add_assoc]

theorem excess (hp : Interior V p) {s : Search V} {ε : ℝ}
    (hg : Guarantees s p (value V p - ε)) (i : V) :
    payoff s i (base i p) - (value V p - ε) ≤ Fintype.card V * ε := by
  have e := single_le_sum (s := univ)
    (f := fun l => payoff s l (base l p) - (value V p - ε))
    (fun l _ => sub_nonneg.mpr (hg.2 l _ (base_attack hp l))) (mem_univ i)
  simp only [sum_sub_distrib, base_sum hg.1 hp, sum_const, card_univ, nsmul_eq_mul] at e
  linarith

def tol (V : Type) [Fintype V] (p ε : ℝ) : ℝ := Fintype.card V * ε / step V p

theorem within_row (hp : Interior V p) {s : Search V} {ε : ℝ}
    (hg : Guarantees s p (value V p - ε)) (x : Valid i j k) (y : Valid i a b) :
    s (last i j k) - s (last i a b) ≤ tol V p ε := by
  have h := hg.2 _ _ (shift_attack hp y x)
  rw [shift_pay hg.1 hp y x] at h
  apply (le_div_iff₀ (weights hp).2.2.1).mpr
  linarith [excess hp hg i]

end Rescue
