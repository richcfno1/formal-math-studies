import Transport
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {A : Finset V} {r : Equiv.Perm V} {i j : V}

def First (r : Equiv.Perm V) (i : V) (A : Finset V) : Prop :=
  ∀ j ∈ A, r i ≤ r j

omit [Fintype V] in
theorem first_iff : First r i A ↔ count i A r = 0 := by
  unfold count
  rw [sum_eq_zero_iff_of_nonneg (fun l _ => by unfold earlier; split <;> norm_num)]
  simp [First, earlier]

omit [Fintype V] in
theorem win_first (h : First r i A) : win i A r = 1 := by
  simp [win, first_iff.mp h]

omit [Fintype V] in
theorem win_later (hi : i ∈ A) (h : First r i A) (hj : j ∈ A) (d : j ≠ i) :
    win j A r = 0 := by
  have e : ¬ First r j A := fun f => d (r.injective (le_antisymm (f _ hi) (h _ hj)))
  simp [win, mt first_iff.mpr e]

abbrev Table (V : Type) := V → Finset V → ℝ

def score (z : Table V) (A : Finset V) (r : Equiv.Perm V) :=
  ∑ i ∈ A, z i A * win i A r

def average (z : Table V) (r : Equiv.Perm V) := ∑ A, score z A r

def marginal (z : Table V) (A : Finset V) := ∑ i ∈ A, z i A

omit [Fintype V] in
theorem score_first (z : Table V) (hi : i ∈ A) (h : First r i A) :
    score z A r = z i A := by
  rw [score, sum_eq_single_of_mem i hi, win_first h, mul_one]
  exact fun j hj d => by rw [win_later hi h hj d, mul_zero]

omit [Fintype V] in
theorem win_sum (h : A.Nonempty) (r : Equiv.Perm V) : ∑ i ∈ A, win i A r = 1 := by
  obtain ⟨i,hi,l⟩ := A.exists_min_image r h
  rw [sum_eq_single_of_mem i hi, win_first l]
  exact fun j hj d => win_later hi l hj d

omit [Fintype V] in
theorem swap_iff (hi : i ∈ A) (hj : j ∈ A) :
    First (r * Equiv.swap i j) i A ↔ First r j A := by
  have e (k : V) (hk : k ∈ A) : Equiv.swap i j k ∈ A := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  constructor
  · intro h l hl
    simpa using h _ (e l hl)
  intro h l hl
  simpa using h _ (e l hl)

theorem same_win (hi : i ∈ A) (hj : j ∈ A) :
    uniform V (win i A) = uniform V (win j A) := by
  rw [← invariant (Equiv.swap i j) (win i A)]
  congr 1
  funext r
  have e : count i A (r * Equiv.swap i j) = 0 ↔ count j A r = 0 :=
    first_iff.symm.trans ((swap_iff hi hj).trans first_iff)
  simp [win, e]

theorem mean_win (hi : i ∈ A) :
    uniform V (win i A) = 1 / A.card := by
  have a : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have b : (fun r => ∑ j ∈ A, win j A r) = fun _ => (1 : ℝ) := by
    funext r; exact win_sum ⟨i,hi⟩ r
  have e := congrArg (uniform V) b
  rw [expect_sum (uniform V) A (fun j r => win j A r), uniform_prob.mass,
    sum_congr rfl (fun j hj => same_win hj hi), sum_const, nsmul_eq_mul] at e
  exact (eq_div_iff a.ne').mpr ((mul_comm _ _).trans e)

theorem mean_score (z : Table V) (A : Finset V) :
    uniform V (score z A) = marginal z A / A.card := by
  unfold score marginal
  rw [expect_sum (uniform V) A (fun i r => z i A * win i A r), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [expect_mul, mean_win hi, one_div]

end Rescue
