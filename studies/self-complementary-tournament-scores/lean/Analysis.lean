import AnalMass

namespace Score
open Finset

theorem coeff_sandwich {a : ℕ → ℕ} (h : Estimates a) {n : ℕ} (hn : 0 < n) :
    (4^n)^4 ≤ 256*n^3*a n^4 ∧ n^3*a n^4 ≤ 1024*(4^n)^4 := by
  obtain ⟨u,v⟩ := mass_sandwich h n
  obtain ⟨g,k⟩ := mark_sandwich h n
  have e : 0 < (n:ℝ) := by positivity
  have l := u.trans (pow_le_pow_left₀ (mass_nn _ _) g 4)
  have r := (pow_le_pow_left₀ (mul_nonneg e.le (scaled_nn _ _)) k 4).trans v
  have ls : (1:ℝ) ≤ 256*(n:ℝ)^3*scaled a n^4 := by
    apply le_of_mul_le_mul_left _ e
    linarith only [l]
  have rs : (n:ℝ)^3*scaled a n^4 ≤ 1024 := by
    apply le_of_mul_le_mul_left _ e
    linarith only [r]
  rw [scaled,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at ls
  rw [scaled,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at rs
  exact ⟨by exact_mod_cast ls,by exact_mod_cast rs⟩

theorem left_transfer {a f : ℕ → ℕ} (h : Estimates a) {n : ℕ}
    (hf : a (n/2-2) ≤ f n) (hn : 4 ≤ n) :
    (2^n)^4 ≤ 268435456*n^3*f n^4 := by
  let k := n/2-2
  have hu : 2^n ≤ 32*4^k := by
    rw [show 32=2^5 by decide,show 4=2^2 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  by_cases hk : k=0
  · change a k ≤ _ at hf
    rw [hk,h.init] at hf
    rw [hk,pow_zero,mul_one] at hu
    have g := Nat.pow_le_pow_left hu 4
    have hn' := Nat.pow_le_pow_left hn 3
    have hf' := Nat.pow_le_pow_left hf 4
    exact g.trans ((by decide : 32^4 ≤ 268435456*(4^3)*(1^4)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hf'))
  · have hd := (coeff_sandwich h (Nat.pos_of_ne_zero hk)).1
    have hl : k ≤ n := by unfold k;omega
    refine (Nat.pow_le_pow_left hu 4).trans ?_
    rw [mul_pow]
    refine (Nat.mul_le_mul_left (32^4) hd).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))
      (Nat.pow_le_pow_left hf 4)

theorem right_transfer {a f : ℕ → ℕ} (h : Estimates a) {n : ℕ}
    (hf : f n ≤ a (n/2)) (hn : 4 ≤ n) :
    n^3*f n^4 ≤ 268435456*(2^n)^4 := by
  let k := n/2
  have hu : 4^k ≤ 2^n := by
    rw [show 4=2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  have hd := (coeff_sandwich h (show 0 < k by unfold k;omega)).2
  have hl : n ≤ 3*k := by unfold k;omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hl 3) (Nat.pow_le_pow_left hf 4)).trans ?_
  rw [mul_pow,mul_assoc]
  refine (Nat.mul_le_mul_left (3^3) hd).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hu 4)

theorem order_of_bounds (a f : ℕ → ℕ) (h : Estimates a)
    (hf : ∀ n : ℕ, 4 ≤ n → a (n/2-2) ≤ f n ∧ f n ≤ a (n/2)) : Order f := by
  refine ⟨268435456,by decide,fun n hn => ?_⟩
  exact ⟨left_transfer h (hf n hn).1 hn,right_transfer h (hf n hn).2 hn⟩

theorem fourth_root_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

theorem order_real (f : ℕ → ℕ) (h : Order f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      c * (2^n / Real.sqrt (Real.sqrt ((n:ℝ)^3))) ≤ (f n:ℝ) ∧
      (f n:ℝ) ≤ C * (2^n / Real.sqrt (Real.sqrt ((n:ℝ)^3))) := by
  obtain ⟨K,hK,hf⟩ := h
  let D := Real.sqrt (Real.sqrt (K:ℝ))
  have hD : 0 < D := by unfold D;positivity
  have e : D^4 = K := fourth_root_eq (Nat.cast_nonneg K)
  refine ⟨1/D,D,by positivity,hD,fun n hn => ?_⟩
  obtain ⟨ha,hb⟩ := hf n hn
  let m := Real.sqrt (Real.sqrt ((n:ℝ)^3))
  have hm : 0 < m := by unfold m;positivity
  have g : m^4 = (n:ℝ)^3 := fourth_root_eq (by positivity)
  change (1/D) * (2^n/m) ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ D * (2^n/m)
  constructor
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hD,div_le_iff₀ hm]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,e,g]
    have l : ((2:ℝ)^n)^4 ≤ K*(n:ℝ)^3*(f n:ℝ)^4 := by exact_mod_cast ha
    linarith only [l]
  · rw [← mul_div_assoc,le_div_iff₀ hm]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,e,g,mul_comm ((f n:ℝ)^4)]
    exact_mod_cast hb

end Score
