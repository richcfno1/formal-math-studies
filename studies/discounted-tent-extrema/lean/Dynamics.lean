import Fold

/-! Orbit notation, clearance and arbitrary backward transport. -/

noncomputable section
namespace Tent

def orbit (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => fold (orbit p n)

def back (p y : ℝ) : ℝ := if p ≤ 1/2 then y/2 else 1-y/2

def pull (p y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => back p (pull (fold p) y n)

def Regular (p : ℝ) : Prop := ∀ i, 0 < clearance (orbit p i)

def Separated (p : ℝ) : Prop := ∃ k : ℕ, ∀ i, (1/2:ℝ)^k ≤ clearance (orbit p i)

def Shell (p x : ℝ) (n : ℕ) : Prop :=
  (1/2:ℝ)^n /8 < |p-x| ∧ |p-x| ≤ (1/2:ℝ)^n /4

variable {x p y : ℝ}

theorem orbit_unit (hp : UnitPt p) (i : ℕ) : UnitPt (orbit p i) := by
  induction i with
  | zero => exact hp
  | succ _ ih => exact fold_unit ih

theorem advance (p : ℝ) (n : ℕ) : orbit p (n+1) = orbit (fold p) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg fold ih

theorem back_props (p : ℝ) (hy : UnitPt y) :
    UnitPt (back p y) ∧ fold (back p y) = y ∧ loss p (back p y) = 0 ∧
      |p-back p y| = (1/2)*|fold p-y| := by
  obtain ⟨a,b⟩ := hy
  unfold back
  split
  next h =>
    rw [loss_low h,fold_left h,fold_left (by linarith : y/2 ≤ 1/2)]
    refine ⟨⟨by linarith,by linarith⟩,by ring,by ring,?_⟩
    rw [show p-y/2=1/2*(2*p-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  next h =>
    rw [loss_high h,fold_right (le_of_not_ge h),fold_right (by linarith : 1/2 ≤ 1-y/2)]
    refine ⟨⟨by linarith,by linarith⟩,by ring,by ring,?_⟩
    rw [show p-(1-y/2)=-(1/2)*(2-2*p-y) by ring,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]

theorem pull_props (p : ℝ) (hy : UnitPt y) (n : ℕ) :
    UnitPt (pull p y n) ∧ orbit (pull p y n) n = y ∧
    |p-pull p y n| = (1/2:ℝ)^n*|orbit p n-y| ∧
    ∀ j < n, loss (orbit p j) (orbit (pull p y n) j) = 0 := by
  induction n generalizing p with
  | zero => simp [pull,orbit,hy]
  | succ n ih =>
    obtain ⟨hx,ho,hd,hl⟩ := ih (fold p)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := back_props p hx
    rw [pull,advance,h₂,h₄,hd,advance p n]
    refine ⟨h₁,ho,by ring,?_⟩
    intro j hj
    cases j with
    | zero => exact h₃
    | succ j =>
      rw [advance,advance,h₂]
      exact hl j (by omega)

theorem reflect_loss (p : ℝ) :
    fold (1-p) = fold p ∧ |p-(1-p)| = clearance p ∧ loss p (1-p) = 2*clearance p := by
  have he : fold (1-p) = fold p := by
    unfold fold
    rw [min_comm (2*(1-p)),show 2-2*(1-p)=2*p by ring,show 2*(1-p)=2-2*p by ring]
  refine ⟨he,?_,?_⟩
  · rw [clearance,show p-(1-p)=-(1-2*p) by ring,abs_neg]
  by_cases h : p ≤ 1/2
  · rw [loss_low h,he,fold_left h,clearance,abs_of_nonneg (by linarith : 0 ≤ 1-2*p)]
    ring
  rw [loss_high h,he,fold_right (le_of_not_ge h),clearance,abs_of_nonpos (by linarith : 1-2*p ≤ 0)]
  ring

theorem shell_step {n : ℕ} (hs : Shell p x (n+1)) (hx : UnitPt x)
    (hl : loss p x = 0) : Shell (fold p) (fold x) n := by
  unfold Shell at *
  rw [free_distance hx hl]
  rw [pow_succ] at hs
  constructor <;> linarith [hs.1,hs.2]

end Tent
