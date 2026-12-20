import Anchor

open Finset
namespace Zigzag
noncomputable section

/-- Rational test functions, closed under the four-unit shift in x.
The last generator allows repeated applications of the reduction. -/
inductive Test : Fn → Prop where
  | const (c : ℝ) : Test (fun _ _ _ => c)
  | x : Test (fun x _ _ => x)
  | y : Test (fun _ y _ => y)
  | z : Test (fun _ _ z => z)
  | add {f g : Fn} : Test f → Test g → Test (fun x y z => f x y z + g x y z)
  | mul {f g : Fn} : Test f → Test g → Test (fun x y z => f x y z * g x y z)
  | inv (k : ℝ) (hk : 0 ≤ k) : Test (fun x y _ => 1/L (x+k*y))

theorem test_neg {f : Fn} (hf : Test f) : Test (fun x y z => -f x y z) := by
  simpa using (Test.const (-1)).mul hf

theorem test_sub {f g : Fn} (hf : Test f) (hg : Test g) :
    Test (fun x y z => f x y z - g x y z) := by
  simpa only [sub_eq_add_neg] using hf.add (test_neg hg)

theorem test_div {f : Fn} (hf : Test f) (k : ℝ) :
    Test (fun x y z => f x y z / k) := by
  simpa only [div_eq_mul_inv] using hf.mul (Test.const k⁻¹)

theorem test_pow {f : Fn} (hf : Test f) (k : ℕ) :
    Test (fun x y z => f x y z ^ k) := by
  induction k with
  | zero => simpa using (Test.const 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem test_inv : Test (fun x _ _ => 1/L x) := by
  simpa using Test.inv 0 le_rfl

theorem test_up : Test up := by
  unfold up
  repeat' first | exact Test.x | exact Test.y | exact Test.z | apply Test.const | apply Test.add | apply Test.mul | apply test_neg

theorem test_G : Test G := by
  unfold G
  repeat' first | exact Test.x | exact Test.y | exact Test.z | apply Test.const | apply Test.add | apply Test.mul | apply test_neg

theorem test_slope {f g : Fn} (hf : Test f) (hg : Test g) :
    Test (fun x y z => slope (f x y z) (g x y z)) := by
  unfold slope
  repeat' first | assumption | apply Test.const | apply Test.add | apply Test.mul

theorem test_bound {f : Fn} (hf : Test f) :
    ∃ c : ℝ, ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      |f x y z| ≤ c := by
  induction hf with
  | const c => exact ⟨|c|,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  | x => exact ⟨1,fun _ _ _ hx h _ _ _ _ => le_trans (abs_of_nonneg hx).le h⟩
  | y => exact ⟨1,fun _ _ _ _ _ hy h _ _ => le_trans (abs_of_nonneg hy).le h⟩
  | z => exact ⟨1,fun _ _ _ _ _ _ _ hz h => le_trans (abs_of_nonneg hz).le h⟩
  | add _ _ ih jh =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := jh
    exact ⟨c+d,fun x y z a b e f g h => (abs_add_le _ _).trans
      (add_le_add (hc x y z a b e f g h) (hd x y z a b e f g h))⟩
  | mul _ _ ih jh =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := jh
    refine ⟨c*d,fun x y z a b e f g h => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hc x y z a b e f g h) (hd x y z a b e f g h)
      (abs_nonneg _) ((abs_nonneg _).trans (hc x y z a b e f g h))
  | inv k hk =>
    refine ⟨1/(5*q/16),fun x y z hx _ hy _ _ _ => ?_⟩
    have hl := L_min (show 0 ≤ x+k*y by positivity)
    have := q_pos
    rw [abs_of_nonneg (div_nonneg (by norm_num) (L_pos (by positivity)).le)]
    gcongr

theorem E_uniform {f : Fn} (hf : Test f) : ∃ c, ∀ n : ℕ, 5 ≤ n → |E n f| ≤ c := by
  obtain ⟨c,hc⟩ := test_bound hf
  exact ⟨c,fun n hn => E_bound hn fun x hx hy =>
    hc x _ _ hx hy (t_pos hn).le (t_le hn) (r_mem n).1 (r_mem n).2⟩

end
end Zigzag
