import Transport

open Finset
namespace Zigzag
noncomputable section

abbrev Observable := {f : Fn // Test f}
def nextTest (f : Observable) : Observable :=
  ⟨Classical.choose (reduction f.2),(Classical.choose_spec (reduction f.2)).1⟩

theorem reduce_next (f : Observable) {n : ℕ} (hn : 5 ≤ n) :
    E n f.1 = f.1 q 0 (r n) + t n * E n (nextTest f).1 :=
  (Classical.choose_spec (reduction f.2)).2 n hn

def iterate (f : Observable) : ℕ → Observable
  | 0 => f
  | k+1 => nextTest (iterate f k)

def coeff (f : Observable) (j : ℕ) (z : ℝ) : ℝ := (iterate f j).1 q 0 z

theorem expansion (f : Observable) (k : ℕ) {n : ℕ} (hn : 5 ≤ n) :
    E n f.1 = (∑ j ∈ range k, coeff f j (r n) * t n ^ j) +
      t n ^ k * E n (iterate f k).1 := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [sum_range_succ,pow_succ,iterate,ih]
    rw [reduce_next (iterate f k) hn]
    unfold coeff
    ring

theorem all_orders {f : Fn} (hf : Test f) :
    ∃ p : ℕ → ℝ → ℝ, (∀ z, p 0 z = f q 0 z) ∧
      ∀ k : ℕ, ∃ c : ℝ, ∀ n : ℕ, 5 ≤ n →
        |E n f - ∑ j ∈ range k, p j (r n) * t n ^ j| ≤ c * t n ^ k := by
  let F : Observable := ⟨f,hf⟩
  refine ⟨coeff F, fun z => rfl, fun k => ?_⟩
  obtain ⟨c,hc⟩ := E_uniform (iterate F k).2
  refine ⟨c,fun n hn => ?_⟩
  have h : E n f = _ := expansion F k hn
  have ht := pow_nonneg (t_pos hn).le k
  rw [h,add_sub_cancel_left,abs_mul,abs_of_nonneg ht,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc n hn) ht

theorem moment_orders (m : ℕ) :
    ∃ p : ℕ → ℝ → ℝ, (∀ z, p 0 z = ((q+1)/2)^m) ∧
      ∀ k : ℕ, ∃ c : ℝ, ∀ n : ℕ, 5 ≤ n →
        |avg n (fun i => ((i:ℝ)/n)^m) - ∑ j ∈ range k, p j (r n) * t n ^ j|
           ≤ c * t n ^ k := by
  have hf : Test (fun x _ _ => ((x+1)/2)^m) :=
    test_pow (test_div (Test.x.add (Test.const _)) _) _
  obtain ⟨p,hp,H⟩ := all_orders hf
  refine ⟨p,hp,fun k => ?_⟩
  obtain ⟨c,hc⟩ := H k
  refine ⟨c,fun n hn => ?_⟩
  have eq (i : ℕ) : (s n i + 1)/2 = (i:ℝ)/n := by
    unfold s
    have h0 : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have := hc n hn
  unfold E at this
  simp_rw [eq] at this
  exact this

end
end Zigzag
