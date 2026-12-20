import Powers

namespace SQ

theorem t_up {i p m : ℕ} (a : Agree t (2*i) (2*p) m) :
    Agree t (3*i) (3*p) ((3*m+1)/2) := by
  intro j hj
  have l := a (2*j/3) (by omega)
  rw [t_rule (3*i+j),t_rule (3*i+j+3*p),
    show (3*i+j+3*p)%3=(3*i+j)%3 by omega,show 2*(3*i+j)/3=2*i+2*j/3 by omega,
    show 2*(3*i+j+3*p)/3=2*i+2*j/3+2*p by omega,l]

theorem x_up {i p m : ℕ} (a : Agree t i p m) : Agree X (3*i) (3*p) (3*m) := by
  intro j hj
  have l := a (j/3) (by omega)
  rw [x_rule (3*i+j),x_rule (3*i+j+3*p),
    show (3*i+j+3*p)%3=(3*i+j)%3 by omega,show (3*i+j)/3=i+j/3 by omega,
    show (3*i+j+3*p)/3=i+j/3+p by omega,l]

def grow : ℕ → ℕ
  | 0 => 1
  | n+1 => (3*grow n+1)/2

theorem grow_lower (k : ℕ) : 3^k ≤ 2^k*grow k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [grow,pow_succ,pow_succ]
    have z : 3*grow k ≤ 2*((3*grow k+1)/2) := by omega
    nlinarith [Nat.mul_le_mul_left (2^k) z]

theorem lift (k i p : ℕ) (a : Agree t (2^k*i) (2^k*p) 1) :
    Agree t (3^k*i) (3^k*p) (grow k) := by
  induction k generalizing i p with
  | zero => simpa [grow] using a
  | succ k ih =>
    rw [pow_succ,mul_assoc,mul_assoc] at a
    have h := ih (2*i) (2*p) a
    rw [show 3^k*(2*i)=2*(3^k*i) by ring, show 3^k*(2*p)=2*(3^k*p) by ring] at h
    rw [grow,pow_succ,show 3^k*3*i=3*(3^k*i) by ring,show 3^k*3*p=3*(3^k*p) by ring]
    exact t_up h

theorem pigeon (b : ℕ) : ∃ j q : ℕ, 1 ≤ q ∧ q ≤ 2 ∧ Agree t (b*j) (b*q) 1 := by
  by_cases h : t 0 = t b
  · refine ⟨0,1,le_rfl,by decide,?_⟩
    intro i hi
    simpa [show i=0 by omega] using h
  by_cases g : t 0 = t (b*2)
  · refine ⟨0,2,by decide,le_rfl,?_⟩
    intro i hi
    simpa [show i=0 by omega] using g
  refine ⟨1,1,le_rfl,by decide,?_⟩
  intro i hi
  have u : t b = t (b*2) := by
    cases z : t 0 <;> cases p : t b <;> cases q : t (b*2) <;> simp_all
  simpa [show i=0 by omega,mul_two] using u

theorem scale_step (m k j : ℕ) (h : 2^j*m ≤ 10*3^j) (l : j ≤ k) :
    2^k*m ≤ 10*3^k := by
  induction k,l using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = 2*(2^k*m) := by ring
      _ ≤ 2*(10*3^k) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by rw [show 2*(10*3^k)=20*3^k by ring,show 10*(3^k*3)=30*3^k by ring]; omega

theorem t_scale_top (k i p m : ℕ) (hp : 0 < p) (u : p ≤ 2*3^k)
    (a : Agree t i p m) : 2^k*m ≤ 10*3^k := by
  obtain ⟨j,q,rfl,hq⟩ := remove_three p hp
  have h := scale hq a
  have l : j ≤ k := by
    by_contra! e
    have g : (3:ℕ)^(k+1) ≤ 3^j := Nat.pow_le_pow_right (by decide) e
    rw [pow_succ] at g
    have s : 3^j ≤ 3^j*q := by
      simpa using Nat.mul_le_mul_left (3^j) (show 1 ≤ q by omega)
    omega
  exact scale_step m k j (by rw [Nat.mul_add] at h; omega) l

theorem sharp_scales (k : ℕ) :
    (∀ i p m : ℕ, 0 < p → p ≤ 6*3^k → Agree X i p m → 2^k*m ≤ 30*3^k) ∧
    (∃ i p m : ℕ, 3*3^k ≤ p ∧ p ≤ 6*3^k ∧ Agree X i p m ∧ 3*3^k ≤ 2^k*m) := by
  constructor
  · intro i p m hp hu a
    by_cases d : p%3=0
    · obtain ⟨p,rfl⟩ := Nat.dvd_of_mod_eq_zero d
      have s := t_scale_top k _ p _ (by omega) (by omega) (x_down a)
      have g := Nat.mul_le_mul_left (2^k) (show m ≤ 3*((m+2)/3) by omega)
      nlinarith
    · have e := x_short a d
      exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) k)
         (show m ≤ 30 by omega)) (le_of_eq (mul_comm _ _))
  · obtain ⟨j,q,h,u,a⟩ := pigeon (2^k)
    have r := lift k j q a
    refine ⟨_,_,_,?_,?_,x_up r,?_⟩
    · nlinarith [Nat.mul_le_mul_left (3^k) h]
    · nlinarith [Nat.mul_le_mul_left (3^k) u]
    · nlinarith [grow_lower k]

end SQ
