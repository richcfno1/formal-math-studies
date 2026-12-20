import Rotation
noncomputable section
namespace Para

def Pell (p q : ℕ) := p^2+1=2*q^2

theorem Pell.next {p q : ℕ} (h : Pell p q) : Pell (3*p+4*q) (2*p+3*q) := by
  unfold Pell at *
  nlinarith only [h]

theorem Pell.small {p q : ℕ} (h : Pell p q) : p < 2*q := by
  unfold Pell at h
  nlinarith

theorem pell_grid (A : ℕ) (hA : 0 < A) :
    ∃ p q : ℕ, Pell p q ∧ A ≤ q ∧ q ≤ 7*A := by
  induction A with
  | zero => contradiction
  | succ a ih =>
    by_cases h : a=0
    · subst a
      exact ⟨1,1,by unfold Pell; decide,by decide,by decide⟩
    obtain ⟨p,q,he,hl,hu⟩ := ih (by omega)
    by_cases h' : a=q
    · have hb := he.small
      exact ⟨_,_,he.next,by omega,by omega⟩
    · exact ⟨p,q,he,by omega,by omega⟩

abbrev root : ℝ := Real.sqrt 2

theorem root_sq : root^2=2 := Real.sq_sqrt (by norm_num)
theorem root_lower : 1 < root := by
  have h : 0 ≤ root := Real.sqrt_nonneg _
  nlinarith [root_sq]

theorem root_upper : root < 3/2 := by nlinarith [root_sq]

theorem rotation_gap {m : ℕ} (hm : 0 < m) : 1 ≤ 4*(m:ℝ)*(1-z root m) := by
  let d := ⌊(m:ℝ)*root⌋ + 1
  have h : (m:ℝ)*root < d := by
    simp [d]
  have hr : 0 < root := zero_lt_one.trans root_lower
  have hq : ((m:ℝ)*root)^2=(2:ℝ)*m^2 := by rw [mul_pow,root_sq,mul_comm]
  have he : (2:ℝ)*m^2 < (d:ℝ)^2 := by
    rw [← hq]
    exact pow_lt_pow_left₀ h (by positivity) (by decide)
  have hZ : 2*(m:ℤ)^2 < d^2 := by exact_mod_cast he
  have hZ' : 2*(m:ℤ)^2+1 ≤ d^2 := by omega
  have hR : (2:ℝ)*m^2+1 ≤ (d:ℝ)^2 := by exact_mod_cast hZ'
  have hd : (d:ℝ) ≤ (m:ℝ)*root+1 := by
    unfold d
    push_cast
    exact add_le_add_left (Int.floor_le _) _
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (d:ℝ)+(m:ℝ)*root ≤ 4*m := by
    linarith only [hd,h1,mul_lt_mul_of_pos_left root_upper (by positivity : 0 < (m:ℝ))]
  have e : 1-z root m=(d:ℝ)-(m:ℝ)*root := by
    unfold d z Int.fract
    push_cast
    ring
  rw [e]
  refine le_trans (b:=((d:ℝ)+m*root)*(d-m*root)) ?_
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h.le))
  nlinarith only [hq,hR]

theorem Pell.error {p q : ℕ} (h : Pell p q) (hq : 0 < q) :
    0 < (q:ℝ)*root-p ∧ ((q:ℝ)*root-p)*q < 1 := by
  have hp : (p:ℝ)^2+1=2*(q:ℝ)^2 := by exact_mod_cast (show p^2+1=2*q^2 from h)
  have e : ((q:ℝ)*root)^2=(p:ℝ)^2+1 := by rw [mul_pow,root_sq,hp,mul_comm]
  have hm : (q:ℝ) < q*root := by
    simpa using mul_lt_mul_of_pos_left root_lower (by positivity : 0 < (q:ℝ))
  have ha : 0 < q*root-p := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  refine ⟨ha,?_⟩
  have hu : (q:ℝ)<q*root+p := hm.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  nlinarith only [e,mul_lt_mul_of_pos_left hu ha]

end Para
