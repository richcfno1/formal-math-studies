import Leaves

noncomputable section
namespace Campbell
open scoped Classical


/-- Parameters for measuring the loss of a non-maximal leaf or a nontrivial sum. -/
structure Safe (b d : ℕ) : Prop where
  two : 2 ≤ b
  pos : 0 < d
  loss : b*5^d ≤ 6^d
  below : ∀ x : ℕ, 0 < x → x < b → b*x^d ≤ b^d

variable {b d x y n c i j r s : ℕ}

theorem expansion (x d : ℕ) : (x+d)*x^d ≤ x*(x+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (x+d)*x^d*(x+1) := by rw [pow_succ];nlinarith [Nat.zero_le (d*x^d)]
      _ ≤ _ := by rw [pow_succ,← mul_assoc];exact Nat.mul_le_mul_right _ ih

theorem loss_succ (hx : 0 < x) (hd : b*x ≤ x+d) : b*x^d ≤ (x+1)^d := by
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← mul_assoc,mul_comm x b]
  exact (Nat.mul_le_mul_right (x^d) hd).trans (expansion ..)

def degree (b : ℕ) := b*(b+5)

theorem safe_general (hb : 2 ≤ b) : Safe b (degree b) := by
  refine ⟨hb,by unfold degree;positivity,loss_succ (by decide) (by unfold degree;nlinarith),?_⟩
  intro x hx hu
  exact (loss_succ hx (show b*x ≤ x+degree b by unfold degree;nlinarith)).trans
    (Nat.pow_le_pow_left hu _)

theorem safe_two : Safe 2 4 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro x hx hu
  rw [show x=1 by omega];decide

def Budget (b d n c r : ℕ) := b^r*n^d ≤ (b^c)^d

theorem Budget.mul (hx : Budget b d x i r) (hy : Budget b d y j s) :
    Budget b d (x*y) (i+j) (r+s) := by
  unfold Budget
  rw [pow_add,pow_add,mul_pow,mul_pow,mul_mul_mul_comm]
  exact Nat.mul_le_mul hx hy

theorem Budget.weaken (hx : Budget b d x i r) (hb : 2 ≤ b) (hj : i≤j) :
    Budget b d x j r :=
  le_trans hx (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hj) _)

theorem Budget.bump (h : Safe b d) (hx : Budget b d x c r) (he : 6*n ≤ 5*x) :
    Budget b d n c (r+1) := by
  have hu : b*n^d ≤ x^d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<5^d by positivity)
    rw [← mul_assoc,mul_comm (5^d) b,← mul_pow]
    exact (Nat.mul_le_mul_right (n^d) h.loss).trans (by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left he d)
  unfold Budget
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ hu).trans hx

theorem Budget.base (b d : ℕ) (x : ℕ) : Budget b d (b^x) x 0 := by
  simp [Budget]

theorem Budget.leaf (h : Safe b d) (hx : 0<x) (hu : x<b) : Budget b d x 1 1 := by
  simpa [Budget] using h.below x hx hu

theorem rank_bound (hb : 2 ≤ b) (hx : Budget b d n c r) {m : ℕ}
    (hn : b^m ≤ n) : r+m*d ≤ c*d := by
  have hu := (Nat.mul_le_mul_left (b^r) (Nat.pow_le_pow_left hn d)).trans hx
  rwa [← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right hb] at hu

end Campbell
