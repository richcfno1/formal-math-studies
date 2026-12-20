import Area

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

theorem ratio_of_turn {t : ℝ} (lo : 1 ≤ 3*t) (hi : 4*t ≤ 3) :
    4 ≤ 7*branch true t ∧ branch true t < 1 ∧
    1 ≤ 4*branch false t ∧ 7*branch false t ≤ 3 := by
  have p : 0 < 1+t := by linarith
  simp only [branch,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

theorem root_odd {g : Palette} {q : ℕ} (a : g.a = 2) (b : q = g.n+2)
    (hn : 40 ≤ g.n) {t : ℝ} (t0 : 4 ≤ 7*t) (t1 : t < 1) :
    Tuned g q t ∧ (root q).safe g t := by
  have h : (40 : ℝ) ≤ g.n := by exact_mod_cast hn
  have D : g.D = 2*g.n+1 := by unfold Palette.D Palette.d; omega
  constructor
  · refine ⟨Or.inl ⟨a,b⟩,by linarith,t1,?_,?_⟩
    · rw [b,a]
      push_cast
      linarith
    · intro _
      apply le_trans _ (neg_le_abs _)
      nlinarith [mul_le_mul_of_nonneg_left t0 (show 0 ≤ (g.n : ℝ)-1 by linarith)]
  intro u v hu vu lat e
  obtain ⟨x,y⟩ := lat
  simp only [root,Nat.mul_one,Nat.mul_zero,Nat.add_zero,b,a] at x y
  rw [show g.n+2-1=g.n+1 by omega] at y
  unfold ulen
  rw [D,root_len (by omega),b]
  change (2*g.n+1)*(2*(g.n+2)+1-2) ≤ u*(g.n+2)+v*1
  by_contra! bad
  obtain ⟨k,hk⟩ := y
  unfold Palette.M at hk
  have kl : 0 < k := by
    by_contra! kc
    rw [show k = 0 by omega,mul_zero] at hk
    nlinarith
  have ku : k < 3 := by
    by_contra! kc
    have f := Nat.mul_le_mul_left (2*g.n*(g.n+1)) kc
    rw [← hk] at f
    rw [show 2*(g.n+2)+1-2=2*g.n+3 by omega] at bad
    nlinarith
  obtain ⟨w,hw⟩ := x
  have f := (abs_lt.mp e).2
  interval_cases k
  · have le : w ≤ g.n := by nlinarith
    have ge : g.n ≤ w := by
      by_contra! z
      have := Nat.mul_le_mul_right (g.n+2) (show w+1 ≤ g.n by omega)
      nlinarith
    have ve : v = 0 := by
      rw [hw,show w=g.n by omega] at hk
      nlinarith
    have ue : (80 : ℝ) ≤ u := by exact_mod_cast (show 80 ≤ u by omega)
    rw [ve] at f
    push_cast at f
    nlinarith
  · have low : 2*g.n ≤ w+1 := by
      by_contra! z
      have := Nat.mul_le_mul_right (g.n+2) (show w+2 ≤ 2*g.n by omega)
      nlinarith
    have vub : v ≤ 2*g.n+2 := by
      have := Nat.mul_le_mul_right (g.n+1) low
      nlinarith
    have vl : (v : ℝ) ≤ 2*g.n + 2 := by exact_mod_cast vub
    have ul : 4*(g.n : ℝ) ≤ u + (2 : ℝ) := by exact_mod_cast (show 4*g.n ≤ u+2 by omega)
    nlinarith [mul_le_mul_of_nonneg_left t0 (Nat.cast_nonneg u)]

theorem root_even {g : Palette} {q : ℕ} (a : g.a = 3) (b : q = g.n)
    (hn : 40 ≤ g.n) {t : ℝ} (t0 : 1 ≤ 4*t) (t1 : 4*t ≤ 3.5)
    (away : 7*t ≤ 3 ∨ 4 ≤ 7*t) : Tuned g q t ∧ (root q).safe g t := by
  have h : (40 : ℝ) ≤ g.n := by exact_mod_cast hn
  have D : g.D = 2*g.n+2 := by unfold Palette.D Palette.d; omega
  constructor
  · refine ⟨Or.inr ⟨a,b⟩,by linarith,by linarith,?_,by omega⟩
    rw [b,a]
    push_cast
    linarith
  intro u v hu vu lat e
  have y := lat.2
  simp only [root,Nat.mul_one,b] at y
  unfold ulen
  rw [D,root_len (by omega),b]
  change (2*g.n+2)*(2*g.n+1-2) ≤ u*g.n+v*1
  by_contra! bad
  obtain ⟨k,hk⟩ := y
  unfold Palette.M at hk
  have aux : u*(g.n-1)+u = u*g.n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have kl : 0 < k := by
    by_contra! kc
    rw [show k = 0 by omega,mul_zero] at hk
    nlinarith
  have ku : k < 2 := by
    by_contra! kc
    have f := Nat.mul_le_mul_left (2*g.n*(g.n+1)) kc
    rw [← hk] at f
    have l := Nat.mul_le_mul_left (2*g.n+2) (Nat.sub_le (2*g.n+1) 2)
    nlinarith
  rw [show k=1 by omega,mul_one] at hk
  have low : 2*g.n+2 ≤ u := by nlinarith
  have high : u ≤ 2*g.n+4 := by nlinarith
  obtain ⟨l,f⟩ := abs_lt.mp e
  have ub : (82 : ℝ) ≤ u := by exact_mod_cast (show 82 ≤ u by omega)
  rcases lt_trichotomy u (2*g.n+3) with z|z|z
  · have uv : v=u := by nlinarith [show u=2*g.n+2 by omega]
    rw [uv] at l
    nlinarith
  · have ve : v=g.n+3 := by nlinarith
    rw [ve,z] at l f
    push_cast at l f
    rcases away with w|w <;> nlinarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg g.n)]
  · have ve : v=4 := by nlinarith [show u=2*g.n+4 by omega]
    rw [ve] at f
    push_cast at f
    nlinarith
end Node

end
end Balance
