import Plus

namespace Shevelev
noncomputable section


def U (z : ℚ) : ℕ → ℚ
  | 0 => 1
  | m+1 => (2*z+(z-m-1)*U z m)/(z+m+1)

theorem factor (z : ℚ) (hz : 0<z) (m : ℕ) : T (-z) m = D (-z) m * U z m := by
  induction m with
  | zero => simp [D,U]
  | succ m ih =>
    have v : 0<z+m+1 := by positivity
    rw [nextT,D.eq_2 (-z) m,ih,U,← mul_div_assoc]
    apply (eq_div_iff v.ne').mpr
    ring

theorem d_nonzero (z : ℚ) (hz : 0<z) (m : ℕ) : D (-z) m ≠ 0 := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D]
    exact mul_ne_zero ih (by linarith)

theorem low (z : ℚ) (hz : 0<z) (hs : 2*z≤1) (m : ℕ) :
    -1 < U z m ∧ U z m ≤ 1 := by
  induction m with
  | zero => norm_num [U]
  | succ m ih =>
    have p : 0<z+m+1 := by positivity
    have t : z-(m:ℚ)-1<0 := by linarith
    rw [U,lt_div_iff₀ p,div_le_iff₀ p]
    constructor
    · linarith [mul_le_mul_of_nonpos_left ih.2 t.le]
    linarith [mul_lt_mul_of_neg_left ih.1 t]

theorem pairU (z : ℚ) (hz : 0<z) (m : ℕ) :
    (z+m+2)*(z+m+1)*U z (m+2) =
      2*z*(2*z-1)+(z-m-2)*(z-m-1)*U z m := by
  have e (i : ℕ) : U z (i+1)*(z+i+1) = 2*z+(z-i-1)*U z i := by
    rw [U,div_mul_cancel₀ _ (by positivity)]
  have t := e (m+1)
  push_cast at t
  linear_combination (z+m+1)*t + (z-m-2)*e m

theorem high (z : ℚ) (hs : 1<2*z) (m : ℕ) :
    0 < U z m ∧ U z m ≤ 2*z := by
  have hz : 0<z := by linarith
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [U]; exact ⟨by norm_num,hs.le⟩
    | succ n =>
      have h := ih n (by omega)
      have p : 0<z+n+1 := by positivity
      constructor
      · by_cases b : (n:ℚ)<z
        · rw [U]
          apply div_pos _ p
          rcases le_or_gt 0 (z-(n:ℚ)-1) with w|w
          · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg w h.1.le)
          have g := mul_pos (sub_pos.mpr b) hz
          linarith [mul_le_mul_of_nonpos_left h.2 w.le]
        push Not at b
        cases n with
        | zero => simp at b; linarith
        | succ m =>
          push_cast at b
          have v := (ih m (by omega)).1
          have d := mul_nonneg_of_nonpos_of_nonpos
            (by linarith : z-(m:ℚ)-2≤0) (by linarith : z-(m:ℚ)-1≤0)
          have u := pairU z hz m
          have w := add_pos_of_pos_of_nonneg
            (mul_pos (by positivity : 0<2*z) (sub_pos.mpr hs)) (mul_nonneg d v.le)
          rw [← u] at w
          exact pos_of_mul_pos_right w (by positivity)
      rw [U,div_le_iff₀ p]
      rcases le_or_gt 0 (z-(n:ℚ)-1) with w|w
      · linarith [mul_le_mul_of_nonneg_left h.2 w,
          mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) hz.le]
      nlinarith [mul_neg_of_neg_of_pos w h.1]

theorem odd_third (k : ℕ) : U (1/3) (2*k+1) ≤ 0 ∧ (0<k → U (1/3) (2*k+1)<0) := by
  induction k with
  | zero => norm_num [U]
  | succ k ih =>
    let m := 2*k+1
    have p := pairU (1/3) (by norm_num) m
    have a : (1/3-(m:ℚ)-2)*(1/3-m-1) ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have b := mul_nonpos_of_nonneg_of_nonpos a (show U (1/3) m ≤ 0 from ih.1)
    have c : U (1/3) (m+2)<0 := by
      apply neg_of_mul_neg_right _ (by positivity : 0 ≤ (1/3+(m:ℚ)+2)*(1/3+m+1))
      rw [p]
      linarith
    rw [show 2*(k+1)+1=m+2 by unfold m;omega]
    exact ⟨c.le,fun _ => c⟩

theorem third (m : ℕ) : U (1/3) m=0 ↔ m=1 := by
  rcases Nat.even_or_odd' m with ⟨k,rfl|rfl⟩
  · cases k with
    | zero => norm_num [U]
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega,U]
      have w := mul_nonneg_of_nonpos_of_nonpos
        (by linarith : (1/3:ℚ)-↑(2*k+1:ℕ)-1 ≤ 0) (odd_third k).1
      exact iff_of_false (div_pos (by linarith) (by positivity)).ne' (by omega)
  by_cases h : k=0
  · subst k; norm_num [U]
  exact iff_of_false ((odd_third k).2 (by omega)).ne (by omega)

end
end Shevelev
