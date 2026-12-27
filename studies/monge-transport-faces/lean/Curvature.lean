import Completion
import Mathlib.Data.Fintype.Prod

/-! Mixed differences classify costs modulo the row and column gauges. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {P Q C D : Grid n m}

def bend (C : Grid n m) (x : Cut n m) : ℝ :=
  C x.1.castSucc x.2.succ + C x.1.succ x.2.castSucc -
  C x.1.castSucc x.2.castSucc - C x.1.succ x.2.succ

def IsMonge (C : Grid n m) : Prop := ∀ x, 0 ≤ bend C x

def SameCost (C D : Grid n m) : Prop :=
  ∃ u : Axis n → ℝ, ∃ v : Axis m → ℝ, ∀ i j, C i j - D i j = u i + v j

theorem zero_bend_additive (h : ∀ x, bend C x = 0) (i : Axis n) (j : Axis m) :
    C i j = C i 0 + (C 0 j - C 0 0) := by
  have hstep (k : Fin n) (l : Axis m) :
      C k.succ l - C k.castSucc l = C k.succ 0 - C k.castSucc 0 := by
    induction l using Fin.induction with
    | zero => rfl
    | succ t ih =>
      have hh := h (k,t)
      simp only [bend] at hh
      linarith
  induction i using Fin.induction with
  | zero => ring
  | succ k ih => linarith [hstep k j]

theorem sameCost_iff : SameCost C D ↔ bend C = bend D := by
  constructor
  · rintro ⟨u,v,h⟩
    funext x
    unfold bend
    linarith only [h x.1.castSucc x.2.succ, h x.1.succ x.2.castSucc,
      h x.1.castSucc x.2.castSucc, h x.1.succ x.2.succ]
  · intro he
    have hz (x : Cut n m) : bend (C-D) x = 0 := by
      have hh := congrFun he x
      simp only [bend, Pi.sub_apply] at hh ⊢
      linarith
    exact ⟨fun i => (C-D) i 0, fun j => (C-D) 0 j - (C-D) 0 0, zero_bend_additive hz⟩

def box (y : Cut n m) : Grid n m :=
  fun i j => if i.val < y.1.val+1 ∧ j.val < y.2.val+1 then 1 else 0

theorem bend_box (x y : Cut n m) :
    bend (box y) x = if x = y then -1 else 0 := by
  simp only [bend, box, Fin.val_castSucc, Fin.val_succ, Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- A cost with the requested curvature and zero last row and column. -/
def encode (w : Cut n m → ℝ) : Grid n m :=
  fun i j => ∑ x, -w x * box x i j

theorem bend_sum (F : Cut n m → Grid n m) (w : Cut n m → ℝ) (x : Cut n m) :
    bend (fun i j => ∑ y, w y * F y i j) x = ∑ y, w y * bend (F y) x := by
  unfold bend
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  ring

theorem bend_encode (w : Cut n m → ℝ) : bend (encode w) = w := by
  funext x
  unfold encode
  rw [bend_sum box (fun y => -w y)]
  simp [bend_box]

def cost (C P : Grid n m) : ℝ := ∑ i, ∑ j, C i j * P i j

theorem gauge_cost (he : SameCost C D) (hp : Plan a b P) (hq : Plan a b Q) :
    cost C P - cost C Q = cost D P - cost D Q := by
  obtain ⟨u,v,h⟩ := he
  have hcost (X : Grid n m) (hx : Plan a b X) :
      cost C X - cost D X = (∑ i, u i * a i) + ∑ j, v j * b j := by
    rw [← hx.2.1, ← hx.2.2]
    unfold cost rows cols
    rw [← sum_sub_distrib]
    simp only [← sum_sub_distrib, ← sub_mul, h, add_mul, sum_add_distrib, mul_sum]
    rw [sum_comm (f := fun i j => v j * X i j)]
  linarith [hcost P hp, hcost Q hq]

def rect (P : Grid n m) (x : Cut n m) := cdf P (x.1.val+1) (x.2.val+1)

theorem cost_box (x : Cut n m) (P : Grid n m) : cost (box x) P = rect P x := by
  unfold cost box rect cdf front
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < x.1.val + 1 <;> simp [hi]

theorem cost_encode (w : Cut n m → ℝ) (P : Grid n m) :
    cost (encode w) P = ∑ x, -w x * rect P x := by
  unfold cost encode
  simp only [sum_mul, mul_assoc]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← cost_box, cost]
  simp only [mul_sum]

theorem cost_gap (C : Grid n m) (hp : Plan a b P) (hq : Plan a b Q) :
    cost C P - cost C Q = ∑ x, bend C x * (rect Q x - rect P x) := by
  rw [gauge_cost (D := encode (bend C)) (sameCost_iff.mpr (bend_encode _).symm) hp hq,
      cost_encode, cost_encode, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  ring

end Monge
