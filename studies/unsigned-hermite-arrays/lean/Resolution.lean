import Installation

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}

def half (u : Signal) := C (1/2:ℝ) * u

def small (s : Station) (u : Signal) (ε : ℝ) :=
  ∀ a : ℝ, ∀ k < s.count a, |display u a k| ≤ ε

def close (s : Station) (p : Signal) (y : Reading) (ε : ℝ) :=
  (∀ a : ℝ, ∀ k < s.count a, |display p a k - y a k| ≤ ε) ∨
  (∀ a : ℝ, ∀ k < s.count a, |display p a k + y a k| ≤ ε)

def bounded (u : Signal) (R : ℝ) := ∀ k, |u.coeff k| ≤ R

theorem half_degree (u : Signal) : (half u).natDegree ≤ u.natDegree :=
  natDegree_C_mul_le ..

theorem undo (u : Signal) : half (u+u) = u := by
  ext n
  rw [half,coeff_C_mul,coeff_add]
  ring

theorem half_at (u : Signal) (a : ℝ) (k : ℕ) :
    display (half u) a k = display u a k / 2 := by
  simp only [display,half,taylor_mul,taylor_C,coeff_C_mul]
  ring

theorem half_bound (u : Signal) (R : ℝ) : bounded (half u) R ↔ bounded u (2*R) := by
  unfold bounded
  refine forall_congr' fun k => ?_
  rw [half,coeff_C_mul,abs_mul,abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
  constructor <;> intro h <;> linarith

variable {s : Station} {p q : Signal} {y : Reading} {ε : ℝ}

theorem shared_ball (hp : close s p y ε) (hq : close s q y ε) :
    small s (half (p-q)) ε ∨ small s (half (p+q)) ε := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · left
    intro a k hk
    rw [half_at]
    have h := abs_le.mp (hp a k hk)
    have h' := abs_le.mp (hq a k hk)
    simp only [display,map_sub,coeff_sub] at h h' ⊢
    rw [abs_le]; constructor <;> linarith
  · right
    intro a k hk
    rw [half_at]
    have h := abs_le.mp (hp a k hk)
    have h' := abs_le.mp (hq a k hk)
    simp only [display,map_add,coeff_add] at h h' ⊢
    rw [abs_le]; constructor <;> linarith
  · right
    intro a k hk
    rw [half_at]
    have h := abs_le.mp (hp a k hk)
    have h' := abs_le.mp (hq a k hk)
    simp only [display,map_add,coeff_add] at h h' ⊢
    rw [abs_le]; constructor <;> linarith
  · left
    intro a k hk
    rw [half_at]
    have h := abs_le.mp (hp a k hk)
    have h' := abs_le.mp (hq a k hk)
    simp only [display,map_sub,coeff_sub] at h h' ⊢
    rw [abs_le]; constructor <;> linarith

theorem exact_close (h : 0 ≤ ε) : close s p (display p) ε :=
  .inl fun _ _ _ => by simpa using h

theorem first_ball (h : small s p ε) (v : Signal) :
    close s (p+v) (display v) ε ∧ close s (v-p) (display v) ε := by
  constructor <;> left <;> intro a k hk
  · simpa [display] using h a k hk
  simpa [display,sub_sub_cancel_left] using h a k hk

theorem second_ball (h : small s q ε) (u : Signal) :
    close s (u+q) (display u) ε ∧ close s (q-u) (display u) ε := by
  constructor
  · left
    intro a k hk
    simpa [display] using h a k hk
  right
  intro a k hk
  simpa [display] using h a k hk

end Herald
