import Tests

open Finset
namespace Zigzag
noncomputable section

theorem test_at {f : Fn} (hf : Test f) : Test (fun _ _ z => f q 0 z) := by
  induction hf with
  | const c => exact Test.const _
  | x => exact Test.const _
  | y => exact Test.const _
  | z => exact Test.z
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv k hk => exact Test.const _

theorem test_shift {f : Fn} (hf : Test f) : Test (fun x y z => f (x+4*y) y z) := by
  induction hf with
  | const c => exact Test.const _
  | x => exact Test.x.add ((Test.const 4).mul Test.y)
  | y => exact Test.y
  | z => exact Test.z
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv k hk =>
    simp_rw [show ∀ x y : ℝ, x+4*y+k*y = x+(4+k)*y from fun x y => by ring]
    exact Test.inv _ (by positivity)

theorem L_recip {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ x+v) :
    1/L (x+v) = 1/L x + v * (-slope x v * (1/L (x+v)) * (1/L x)) := by
  have h1 := (L_pos hx).ne'
  have h2 := (L_pos hv).ne'
  field_simp
  linarith [L_diff x v]

theorem difference {f : Fn} (hf : Test f) :
    ∃ d : Fn, Test d ∧ ∀ x y z, 0 ≤ x → 0 ≤ y →
      f (x+4*y) y z = f x y z + 4*y*d x y z := by
  induction hf with
  | const c => exact ⟨_,Test.const 0,by intros; ring⟩
  | x => exact ⟨_,Test.const 1,by intros; ring⟩
  | y => exact ⟨_,Test.const 0,by intros; ring⟩
  | z => exact ⟨_,Test.const 0,by intros; ring⟩
  | add _ _ ih jh =>
    obtain ⟨_,hd,h⟩ := ih
    obtain ⟨_,he,g⟩ := jh
    exact ⟨_,hd.add he,fun x y z hx hy => by dsimp only; rw [h _ _ _ hx hy,g _ _ _ hx hy];ring⟩
  | mul hf hg ih jh =>
    obtain ⟨_,hd,h⟩ := ih
    obtain ⟨_,he,g⟩ := jh
    refine ⟨_, (hd.mul (test_shift hg)).add (hf.mul he),?_⟩
    intro x y z hx hy
    dsimp only
    rw [h _ _ _ hx hy,g _ _ _ hx hy]
    ring
  | inv k hk =>
    have hr := Test.inv k hk
    have hs := test_slope (Test.x.add ((Test.const k).mul Test.y)) ((Test.const 4).mul Test.y)
    refine ⟨_,((test_neg hs).mul (test_shift hr)).mul hr,?_⟩
    intro x y z hx hy
    dsimp only
    rw [show x+4*y+k*y = x+k*y+4*y by ring]
    exact L_recip (by positivity) (by positivity)

theorem split_at {f : Fn} (hf : Test f) :
    ∃ A B : Fn, Test A ∧ Test B ∧ ∀ x y z, 0 ≤ x → 0 ≤ y →
      f x y z = f q 0 z + (x-q)*A x y z + y*B x y z := by
  induction hf with
  | const c => exact ⟨_,_,Test.const 0,Test.const 0,by intros; ring⟩
  | x => exact ⟨_,_,Test.const 1,Test.const 0,by intros; ring⟩
  | y => exact ⟨_,_,Test.const 0,Test.const 1,by intros; ring⟩
  | z => exact ⟨_,_,Test.const 0,Test.const 0,by intros; ring⟩
  | add _ _ ih jh =>
    obtain ⟨_,_,ha,hb,h⟩ := ih
    obtain ⟨_,_,hc,hd,g⟩ := jh
    refine ⟨_,_,ha.add hc,hb.add hd,?_⟩
    intro x y z hx hy
    dsimp only
    rw [h _ _ _ hx hy,g _ _ _ hx hy]
    ring
  | mul hf hg ih jh =>
    obtain ⟨_,_,ha,hb,h⟩ := ih
    obtain ⟨_,_,hc,hd,g⟩ := jh
    refine ⟨_,_,(ha.mul hg).add ((test_at hf).mul hc),
      (hb.mul hg).add ((test_at hf).mul hd),?_⟩
    intro x y z hx hy
    dsimp only
    rw [h _ _ _ hx hy,g _ _ _ hx hy]
    ring
  | inv k hk =>
    have hr := Test.inv k hk
    have hs := test_slope (Test.const q)
      ((test_sub Test.x (Test.const q)).add ((Test.const k).mul Test.y))
    have hd := ((test_neg hs).mul hr).mul (Test.const (1/L q))
    refine ⟨_,_,hd,(Test.const k).mul hd,?_⟩
    intro x y z hx hy
    dsimp only
    have H := L_recip q_pos.le (show 0 ≤ q + (x-q+k*y) by linarith [mul_nonneg hk hy])
    rw [show q + (x-q+k*y) = x+k*y by ring] at H
    rw [mul_zero,add_zero]
    exact H.trans (by ring)

end
end Zigzag
