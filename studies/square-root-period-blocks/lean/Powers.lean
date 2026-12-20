import Continuant

namespace Center

def spanM (A : M) (x y : ℤ) : M := ⟨x*A.p+y,x*A.q,x*A.r,x*A.s+y⟩

theorem reduce_power (A : M) (x y : ℤ) :
    mul A (spanM A x y) = spanM A (x*(A.p+A.s)+y) (-x*det A) := by
  simp only [mul,spanM,det,M.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem positive_factor {v : List ℤ} (hv : good v) (k : ℕ) :
    ∃ x y, 0 < x ∧ mat (copies v (k+1)) = spanM (mat v) x y := by
  induction k with
  | zero =>
    refine ⟨1,0,by decide,?_⟩
    simp [copies,spanM]
  | succ k ih =>
    obtain ⟨x,y,hx,he⟩ := ih
    have hp := (bounds (copies_good hv (k+1))).1
    rw [he] at hp
    simp only [spanM] at hp
    have hs := (bounds hv).2.2.2.1
    rw [copies_step,mat_append,he,reduce_power]
    exact ⟨_,_,by nlinarith,rfl⟩

theorem repeat_iff {v : List ℤ} (hv : good v) {k : ℕ} (hk : 0 < k) :
    balance (mat (copies v k)) = 0 ↔ balance (mat v) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨x,y,hx,he⟩ := positive_factor hv j
  have hd : balance (mat (copies v (j+1))) = x * balance (mat v) := by
    rw [he]; simp only [balance,spanM]; ring
  rw [hd,mul_eq_zero]
  simp [hx.ne']

def wing (w : List ℤ) := w ++ [1]

def inner (w : List ℤ) (a : ℤ) :=
  wing w ++ [a-1] ++ (wing w).reverse

def period (w : List ℤ) (a : ℤ) := inner w a ++ [2*a]

theorem period_length (w : List ℤ) (a : ℤ) :
    (period w a).length=2*w.length+4 := by simp [period,inner,wing]; omega

theorem wing_good {w : List ℤ} (h : good w) : good (wing w) :=
  app_good h (by simp [good])

theorem inner_good {w : List ℤ} (h : good w) {a : ℤ} (ha : 2 ≤ a) :
    good (inner w a) :=
  app_good (app_good (wing_good h) (by simp [good]; omega)) (rev_good (wing_good h))

theorem wing_mat (w : List ℤ) : mat (wing w) =
    ⟨(mat w).p+(mat w).q,(mat w).p,(mat w).r+(mat w).s,(mat w).r⟩ := by
  simp [wing,mat_append,mat,unitM,mul,symbol]

theorem wing_condition (w : List ℤ) :
    (mat (wing w)).p + (mat (wing w)).r = 2*(mat (wing w)).q ↔ balance (mat w) = 0 := by
  simp only [wing_mat,balance]
  omega

def valid (A : M) :=
  A.r < A.p ∧ 0 < A.r ∧ 0 ≤ A.s ∧ A.s ≤ A.r ∧ A.p ≤ 2*A.q ∧
    A.q ≤ A.p ∧ det A ^ 2 = 1

theorem wing_valid {w : List ℤ} (h : good w) (hne : w ≠ []) :
    valid (mat (wing w)) := by
  have h₁ := (bounds (wing_good h)).2.2.2.2
  have h₂ := (bounds (wing_good h)).2.2.2.1
  have h₃ := bound_q (wing_good h)
  have h₄ := nonempty_cols (wing_good h) (by simp [wing])
  have h₅ : (mat (wing w)).p ≤ 2*(mat (wing w)).q := by
    simp only [wing_mat]; have := bound_q h; omega
  refine ⟨?_,h₄.1,h₂,h₄.2,h₅,h₃,unimodular _⟩
  cases w with
  | nil => contradiction
  | cons d w =>
    have hd := h d (by simp)
    have ht : good w := by intro x hx; exact h x (by simp [hx])
    have hp := (bounds (wing_good ht)).1
    have hr := (nonempty_cols (wing_good ht) (by simp [wing])).1
    change (mat (d :: wing w)).r < (mat (d :: wing w)).p
    simp [mat,mul,symbol]
    nlinarith

theorem mixed (m : ℤ) : balance (mat [1,m,2*m+1]) = 0 := by
  simp [balance,mat,unitM,mul,symbol]
  ring

end Center
