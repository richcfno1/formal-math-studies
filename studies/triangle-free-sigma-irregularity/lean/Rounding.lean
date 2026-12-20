import Mathlib.Data.Int.Interval
import Pairs

/-! Exact integer optimization. We compare adjacent products at the
crossing, without introducing square roots or floating-point choices. -/
namespace Irregularity
open Finset
open scoped Classical

def Scope (m k : ℤ) : Prop := (k=0 ∧ 2≤m) ∨ (k=1 ∧ 10≤m)
def Admissible (m k a : ℤ) : Prop := k+1 ≤ a ∧ k+1 ≤ m-a
def residual (m k a : ℤ) := m^2 - 8*(a*(m-a)-k)
def loss (m k a : ℤ) := (residual m k a)^2 + 16*m*k*(m-2)
def Best (m k a : ℤ) : Prop :=
  Admissible m k a ∧ ∀ t, Admissible m k t → loss m k a ≤ loss m k t

variable {m k a : ℤ}

theorem exists_best (h : Scope m k) : ∃ a, Best m k a := by
  have u : (Icc (k+1) (m-k-1)).Nonempty := by
    refine ⟨k+1,mem_Icc.mpr ⟨le_rfl,?_⟩⟩
    unfold Scope at h; omega
  obtain ⟨a,ha,r⟩ := exists_min_image _ (loss m k) u
  rw [mem_Icc] at ha
  exact ⟨a,⟨by omega,by omega⟩,fun t ht => r t (mem_Icc.mpr (by unfold Admissible at ht; omega))⟩

theorem crossing (h : Scope m k) (start : 0 ≤ residual m k (k+1)) :
    ∃ a, Admissible m k a ∧ Admissible m k (a+1) ∧
      0 ≤ residual m k a ∧ residual m k (a+1) < 0 ∧ a < m/2 := by
  let T := (Icc (k+1) (m/2)).filter (fun i => 0 ≤ residual m k i)
  have ne : T.Nonempty := by
    exact ⟨k+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by unfold Scope at h; omega⟩,start⟩⟩
  obtain ⟨a,ha,top⟩ := exists_max_image T (fun i => i) ne
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  rw [mem_Icc] at h1
  have endpt : residual m k (m/2) < 0 := by
    unfold residual Scope at *
    have cases : m=2*(m/2) ∨ m=2*(m/2)+1 := by omega
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases cases with e|e <;>
      nlinarith [congrArg (fun x : ℤ => x*x) e,congrArg (fun x : ℤ => x*(m/2)) e]
  have ne : a ≠ m/2 := by intro e; rw [e] at h2; omega
  refine ⟨a,⟨by omega,by omega⟩,⟨by omega,by omega⟩,h2,?_,by omega⟩
  by_contra! u
  have := top (a+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,u⟩)
  omega

theorem rounding (h : Scope m k) (ha : Best m k a) (start : 0 ≤ residual m k (k+1)) :
    loss m k a ≤ 16*(m-3)^2 + 16*m*k*(m-2) := by
  obtain ⟨b,t,v,l,r,ll⟩ := crossing h start
  have bb : 1 ≤ b := by unfold Admissible at t; unfold Scope at h; omega
  have diff : residual m k b - residual m k (b+1) = 8*(m-2*b-1) := by
    unfold residual; ring
  rcases le_total (residual m k b) (-residual m k (b+1)) with p|p
  · refine (ha.2 _ t).trans ?_
    unfold loss
    nlinarith only [mul_nonneg (show 0 ≤ 4*(m-3) - residual m k b by omega)
      (show 0 ≤ 4*(m-3)+residual m k b by omega)]
  · refine (ha.2 _ v).trans ?_
    unfold loss
    nlinarith only [mul_nonneg (show 0 ≤ 4*(m-3) - residual m k (b+1) by omega)
      (show 0 ≤ 4*(m-3)+residual m k (b+1) by omega)]

theorem above_constant (x : ℤ) (hx : 0 ≤ x) : 0 ≤ x^3 := by positivity

theorem Best.strict (ha : Best m k a) (h : Scope m k) (u : 4 ≤ m) :
    loss m k a < m^2*(2*m-1) ∧
    loss m k a < 32*m*(m-3) ∧
    (k=0 → loss m k a < 16*m*(m-2)) := by
  rcases h with ⟨rfl,r⟩|⟨rfl,r⟩
  · by_cases s : m < 7
    · have p := ha.2 1 ⟨by decide,by omega⟩
      unfold loss residual at *
      interval_cases m <;> norm_num at p ⊢ <;> omega
    have b : 0 ≤ residual m 0 (0+1) := by unfold residual; nlinarith
    have bound := rounding (Or.inl ⟨rfl,r⟩) ha b
    have pos := above_constant (m-7) (by omega)
    refine ⟨?_,?_,fun _ => ?_⟩ <;> nlinarith [sq_nonneg (m-7)]
  · by_cases s : m < 14
    · have p := ha.2 2 ⟨by decide,by omega⟩
      unfold loss residual at *
      interval_cases m <;> norm_num at p ⊢ <;> omega
    have b : 0 ≤ residual m 1 (1+1) := by unfold residual; nlinarith
    have bound := rounding (Or.inr ⟨rfl,r⟩) ha b
    have pos := above_constant (m-14) (by omega)
    refine ⟨?_,?_,by simp⟩ <;> nlinarith [sq_nonneg (m-14)]

end Irregularity
