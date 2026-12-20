import Formula

noncomputable section
namespace Up
open Polynomial Finset

variable {r d : ℕ} {x y : ℝ}

def run (d : ℕ) (t : ℝ) : ℝ := ∏ i ∈ range d, (t - i)

theorem run_factorial (d : ℕ) : run d d = d.factorial := by
  simpa [run] using falling (le_refl d)

theorem run_succ (d : ℕ) (t : ℝ) : run (d+1) t = run d t * (t-d) := by
  simp only [run,prod_range_succ]

theorem run_pos (h : (d : ℝ) ≤ x) : 0 < run d x := by
  refine prod_pos fun i hi => sub_pos.mpr (lt_of_lt_of_le ?_ h)
  exact_mod_cast mem_range.mp hi

theorem run_mono (h : (d : ℝ) ≤ x) (g : x ≤ y) : run d x ≤ run d y := by
  unfold run
  refine prod_le_prod₀ ?_ (fun i _ => sub_le_sub_right g _)
  intro i hi
  have : (i : ℝ) < d := by exact_mod_cast mem_range.mp hi
  linarith

theorem run_bound (h : 0 ≤ x) (g : x ≤ d) : |run d x| ≤ d.factorial := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    push_cast at g
    by_cases u : x ≤ d
    · rw [run_succ,abs_mul,Nat.factorial_succ,Nat.cast_mul,mul_comm]
      apply mul_le_mul _ (ih u) (abs_nonneg _) (Nat.cast_nonneg _)
      rw [abs_of_nonpos (by linarith)]
      push_cast
      linarith
    · rw [run_succ,abs_mul,abs_of_pos (run_pos (le_of_not_ge u)),abs_of_pos (by linarith)]
      have e : run d (d+1) = (d+1).factorial := by
        have t := run_factorial (d+1)
        rw [run_succ] at t
        push_cast at t
        simpa using t
      rw [← e]
      have p := run_pos (le_of_not_ge u)
      exact (mul_le_of_le_one_right p.le (by linarith)).trans (run_mono (le_of_not_ge u) g)

theorem at_top (r d : ℕ) : value r d (r+d+1) = height r d := by
  rw [value,height,← run_factorial,run]
  congr 1
  apply prod_congr rfl
  intros
  ring

theorem right_unique (h : (r : ℝ)+1 ≤ x) (e : value r d x = height r d) :
    x = r+d+1 := by
  have g : value r d x = x * run d (x - (r+1)) := by
    unfold value run
    congr 1
    apply prod_congr rfl
    intros
    ring
  have p : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [g,height] at e
  rcases lt_trichotomy x (r+d+1 : ℝ) with l|l|l
  · have u := (le_abs_self _).trans (run_bound (d := d) (x := x-(r+1)) (by linarith) (by linarith))
    nlinarith [show (0:ℝ) ≤ x by linarith]
  · exact l
  · have u := run_mono (d := d) (x := d) (y := x-(r+1)) le_rfl (by linarith)
    rw [run_factorial] at u
    nlinarith [show (0:ℝ) ≤ x by linarith]

theorem value_zero (r d : ℕ) {i : ℕ} (hi : i < d) :
    value r d (r+1+i) = 0 := by
  rw [value,prod_eq_zero (mem_range.mpr hi) (by ring),mul_zero]

theorem integral {r d : ℕ} (e : value r d x = height r d) : IsIntegral ℤ x := by
  let T : ℤ[X] := ∏ i ∈ range d, (X - C ((r : ℤ)+1+i))
  have u : T.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  refine ⟨X * T - C (((r : ℤ)+d+1)*d.factorial), (monic_X.mul u).sub_of_left ?_, ?_⟩
  · apply lt_of_le_of_lt degree_C_le
    rw [degree_eq_natDegree (monic_X.mul u).ne_zero,mul_comm,natDegree_mul_X u.ne_zero]
    exact_mod_cast Nat.succ_pos _
  · change aeval x (X * T - C (((r : ℤ)+d+1)*d.factorial)) = 0
    simp only [T,map_sub, map_mul, map_prod, aeval_X,aeval_C,sub_eq_zero]
    push_cast
    exact e

theorem irrational_between {a : ℤ} (e : value r d x = height r d)
    (l : (a : ℝ) < x) (u : x < a+1) : Irrational x := by
  intro g
  obtain ⟨i,rfl⟩ := (integral e).mem_range_ratCast_iff.mp g
  have l' : a < i := by exact_mod_cast l
  have u' : i < a+1 := by exact_mod_cast u
  omega
end Up
