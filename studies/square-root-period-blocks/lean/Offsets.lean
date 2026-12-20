import Strings

namespace Center

def middle (w : List ℤ) (t : ℤ) := w++[t]++w.reverse

def shifted (w : List ℤ) (a c : ℤ) := middle w (a+c) ++ [2*a]

theorem middle_mat (w : List ℤ) (t : ℤ) :
    mat (middle w t)=mirror (mat w) (t+1) := by
  simp only [middle,mat_append,mat_reverse,mat,mul_unit,mirror,add_sub_cancel_right]

theorem middle_symmetric (w : List ℤ) (t : ℤ) :
    (mat (middle w t)).r=(mat (middle w t)).q := by
  rw [middle_mat]
  simp only [mirror,mul,symbol,tr]; ring

theorem offset_residual {w : List ℤ} (hw : good w) {a c D : ℤ}
    (ha : 2 ≤ a) (ht : 0 < a+c) (h : showsBlock a D (shifted w a c)) :
    residual (mirror (mat w) (a+c+1)) a (D-a^2)=0 := by
  have hm : good (middle w (a+c)) :=
    app_good (app_good hw (by simp [good,ht])) (rev_good hw)
  have hg : good (shifted w a c) := app_good hm (by simp [good];omega)
  obtain ⟨hx,hf,hp⟩ := (digits_path hg (by simp [shifted]) _ _).mp h
  have hd : (0:ℝ) ≤ D := by
    by_contra! hc
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    rw [Real.sqrt_eq_zero_of_nonpos hc.le] at hx
    linarith
  have hs : (Real.sqrt D)^2=(a:ℝ)^2+((D-a^2:ℤ):ℝ) := by
    rw [Real.sq_sqrt hd];push_cast;ring
  rw [← middle_mat]
  exact (cycle_any hm (middle_symmetric _ _) ha hx hf hs).mp hp

theorem offset_condition {w : List ℤ} (hw : good w) (hne : w ≠ []) {a c D : ℤ}
    (ha : 5+3*|c| ≤ a) (h : showsBlock a D (shifted w a c)) :
    (mat w).r=2*(mat w).q+c*(mat w).p ∧ (c=0 ∨ c= -1) := by
  have h₁ := le_abs_self c
  have h₂ := neg_le_abs c
  have h₃ := abs_nonneg c
  have hr := offset_residual hw (by omega) (by omega) h
  let A := mat w
  let d := D-a^2
  let T := (a+c)*A.p+2*A.q
  let u := A.p^2*d-2*a*A.p*A.r-A.r^2
  have hu : det A ^ 2=1 := unimodular _
  have ho : u*T - 2*det A*(a*A.p+A.r)=0 := by
    change residual (mirror A (a+c+1)) a d=0 at hr
    unfold u T
    simp only [residual,mirror,mul,symbol,tr,det] at hr ⊢
    linear_combination A.p*hr
  let k := det A*u
  have hk : k*T=2*(a*A.p+A.r) := by
    unfold k
    linear_combination det A*ho + 2*(a*A.p+A.r)*hu
  obtain ⟨hp0,_,_,_,hrp0⟩ := bounds hw
  have hp : 0 < A.p := hp0
  have hrp : A.r ≤ A.p := hrp0
  have hqp : A.q ≤ A.p := bound_q hw
  have hr' : 0 < A.r := (nonempty_cols hw hne).1
  have hq : 0 < A.q := by
    have := (nonempty_cols (rev_good hw) (by simpa using hne)).1
    simpa [mat_reverse,tr] using this
  have hl : T < 2*(a*A.p+A.r) := by
    unfold T
    nlinarith [mul_le_mul_of_nonneg_right (show c+3 ≤ a by omega) hp.le]
  have hh : 2*(a*A.p+A.r) < 3*T := by
    unfold T
    nlinarith [mul_le_mul_of_nonneg_right (show 5 ≤ a+3*c by omega) hp.le]
  have ht : 0 < T := by linarith
  have hkl : 1 < k := by by_contra! hc; nlinarith
  have hku : k < 3 := by by_contra! hc; nlinarith
  rw [show k=2 by omega] at hk
  unfold T at hk
  have he : A.r=2*A.q+c*A.p := by nlinarith
  exact ⟨he,by by_contra! hc; rcases (by omega : 1 ≤ c ∨ c ≤ -2) with h'|h' <;> nlinarith⟩

theorem center_a {v : List ℤ} (hv : good v) (hne : v ≠ []) {k : ℕ} (hk : 0 < k)
    {a D : ℤ} (ha : 5 ≤ a) (h : showsBlock a D (shifted (copies v k) a 0)) :
    (mat v).r=2*(mat v).q := by
  have he := (offset_condition (copies_good hv _) (copies_ne hne hk) (by simpa using ha) h).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨x,y,hx,hxy⟩ := positive_factor hv j
  rw [hxy] at he
  simp only [spanM,zero_mul,add_zero] at he
  apply mul_left_cancel₀ hx.ne'
  nlinarith

end Center
