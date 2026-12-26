import Fibre
import Mathlib.Tactic.Ring

namespace BarWindow

def CloseStrip (w : ℕ) (R S : Table) (δ : ℤ) :=
  ∀ i d, d ≤ w+1 → R i d - δ ≤ S i d ∧ S i d ≤ R i d + δ

def loss (δ : ℤ) (k : ℕ) := (2 * (k:ℤ) + 1) * δ

variable {w n : ℕ} {R S : Table} {δ : ℤ}

theorem loss_succ (δ : ℤ) (k : ℕ) : loss δ (k+1) = loss δ k + 2 * δ := by
  simp only [loss,Nat.cast_add,Nat.cast_one]
  ring

theorem high_stable (h : CloseStrip w R S δ) (i d : ℕ) :
    top (base w R) (edge w R) i d - δ ≤ top (base w S) (edge w S) i d ∧
    top (base w S) (edge w S) i d ≤ top (base w R) (edge w R) i d + δ := by
  induction d generalizing i with
  | zero => exact h i w (by omega)
  | succ d ih =>
    rw [high_step,high_step]
    have he : edge w R i - δ ≤ edge w S i ∧ edge w S i ≤ edge w R i + δ := h i _ le_rfl
    have := ih (i+1)
    omega

theorem low_stable (hr : Local n w R) (hs : Local n w S) (h : CloseStrip w R S δ)
    (i k : ℕ) :
    bottom (base w R) (edge w R) i (k+1) - loss δ k ≤ bottom (base w S) (edge w S) i (k+1) ∧
    bottom (base w S) (edge w S) i (k+1) ≤ bottom (base w R) (edge w R) i (k+1) + loss δ k := by
  induction k generalizing i with
  | zero =>
    have h₁ := congrFun (least_fit (local_boundary hr)).2.2 i
    have h₂ := congrFun (least_fit (local_boundary hs)).2.2 i
    unfold joint at h₁ h₂
    simp only [zero_add,h₁,h₂,loss,Nat.cast_zero,mul_zero,one_mul]
    exact h i _ le_rfl
  | succ k ih =>
    rw [low_step _ (k+1),low_step _ (k+1),loss_succ]
    have he : edge w R i - δ ≤ edge w S i ∧ edge w S i ≤ edge w R i + δ := h i _ le_rfl
    have hh : base w R (i+1) - δ ≤ base w S (i+1) ∧
        base w S (i+1) ≤ base w R (i+1) + δ := h (i+1) w (by omega)
    have := ih (i+1)
    omega

theorem stable (hr : Local n w R) (hs : Local n w S) (h : CloseStrip w R S δ)
    (i k : ℕ) (s t : ℤ) :
    let d := w + (k+1)
    let a := max (loss δ k) (δ + |s-t|)
    upper w R i d - δ ≤ upper w S i d ∧ upper w S i d ≤ upper w R i d + δ ∧
    lower w R i d - loss δ k ≤ lower w S i d ∧ lower w S i d ≤ lower w R i d + loss δ k ∧
    centre w R s i d - a ≤ centre w S t i d ∧ centre w S t i d ≤ centre w R s i d + a := by
  dsimp only
  unfold centre toward upper lower
  simp only [patch_eq _ _ _ w (w+(k+1)) (by omega),Nat.add_sub_cancel_left]
  have := high_stable h i (k+1)
  have := low_stable hr hs h i k
  have := le_abs_self (s-t)
  have := neg_le_abs (s-t)
  omega

def flat (n : ℕ) (a b : ℤ) (i d : ℕ) :=
  if i+d < n then if d = 0 then a else b else 0

theorem flat_local {a b : ℤ} (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) : Local n 0 (flat n a b) := by
  unfold Local flat
  refine ⟨?_,?_,?_,?_⟩
  · intro i d _ h
    simp [Nat.not_lt.mpr h]
  · intro i d _
    split_ifs <;> omega
  · intro i d hd
    split_ifs <;> omega
  · intro i d hd
    omega

theorem flat_low {a b : ℤ} (ha : b ≤ a) (hz : 0 ≤ a) (i d : ℕ) (hi : i+d < n) :
    bottom (base 0 (flat n a b)) (edge 0 (flat n a b)) i d =
      max 0 (a - (d:ℤ) * (a-b)) := by
  induction d generalizing i with
  | zero =>
    change base 0 (flat n a b) i = _
    simp [base,spine,tail,flat,show i < n by omega,hz]
  | succ d ih =>
    rw [low_step,ih _ (by omega)]
    have he : edge 0 (flat n a b) i = b := by
      simp [edge,joint,tail,flat,show i+1 < n by omega]
    have hh : base 0 (flat n a b) (i+1) = a := by
      simp [base,spine,tail,flat,show i+1 < n by omega]
    rw [he,hh,Nat.cast_succ,add_mul,one_mul]
    omega

/-- A pair of finite, feasible strips realizes the full loss, at every depth. -/
theorem sharp (k : ℕ) (hδ : 0 ≤ δ) :
    ∃ R S, Local (k+2) 0 R ∧ Local (k+2) 0 S ∧ CloseStrip 0 R S δ ∧
      lower 0 R 0 (k+1) - lower 0 S 0 (k+1) = loss δ k := by
  let m := loss δ k
  have hm : δ ≤ m := by
    have hx : 0 ≤ (k:ℤ) * δ := mul_nonneg (by omega) hδ
    unfold m loss
    linarith
  refine ⟨flat (k+2) m m,flat (k+2) (m+δ) (m-δ),
    flat_local (by omega) le_rfl _,flat_local (by omega) (by omega) _,?_,?_⟩
  · intro i d _
    unfold flat
    split_ifs <;> omega
  · unfold lower
    rw [patch_eq _ _ _ _ _ (by omega),patch_eq _ _ _ _ _ (by omega),Nat.sub_zero,
      flat_low le_rfl (by omega) _ _ (by omega),flat_low (by omega) (by omega) _ _ (by omega)]
    have he : m+δ - ((k+1:ℕ):ℤ) * (m+δ-(m-δ)) = 0 := by
      unfold m loss
      rw [Nat.cast_succ]
      ring
    rw [he,sub_self,mul_zero,sub_zero,max_self,max_eq_right (by omega),sub_zero]

end BarWindow
