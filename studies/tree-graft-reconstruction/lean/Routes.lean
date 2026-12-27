import Backbone
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Complete symmetric nonnegative pair budgets and their path closure.
A route records a base allowance and a rate of relaxation.
-/

noncomputable section
namespace Graft

structure Budget (V : Type) where
  base : V → V → ℝ
  rate : V → V → ℝ
  base_symm : ∀ u v, base u v = base v u
  rate_symm : ∀ u v, rate u v = rate v u
  base_ok : ∀ u v, 0 ≤ base u v
  rate_ok : ∀ u v, 0 ≤ rate u v

variable {V : Type} (B : Budget V) (r : ℝ)

def allowance (u v : V) := B.base u v + r*B.rate u v

inductive Route : V → V → ℝ → ℝ → Prop where
  | stay (u : V) : Route u u 0 0
  | direct (u v : V) : Route u v (B.base u v) (B.rate u v)
  | join {u v z : V} {b c w t : ℝ} : Route u v b w → Route v z c t →
    Route u z (b+c) (w+t)

theorem route_nonneg {u v : V} {c w : ℝ} (h : Route B u v c w) :
    0 ≤ c ∧ 0 ≤ w := by
  induction h with
  | stay => exact ⟨le_rfl,le_rfl⟩
  | direct u v => exact ⟨B.base_ok u v, B.rate_ok u v⟩
  | join _ _ ih ik => exact ⟨add_nonneg ih.1 ik.1, add_nonneg ih.2 ik.2⟩

theorem reverse_route {u v : V} {c w : ℝ} (h : Route B u v c w) :
    Route B v u c w := by
  induction h with
  | stay u => exact .stay u
  | direct u v => rw [B.base_symm, B.rate_symm]; exact .direct v u
  | @join u v z b c w t _ _ ih ik =>
    rw [add_comm b c, add_comm w t]
    exact .join ik ih

def costs (u v : V) := {x : ℝ | ∃ c w, Route B u v c w ∧ x = c + r*w}

def shortest (u v : V) := sInf (costs B r u v)

theorem direct_mem (u v : V) : allowance B r u v ∈ costs B r u v :=
  ⟨_, _, .direct u v, rfl⟩

theorem costs_exist (u v : V) : (costs B r u v).Nonempty := ⟨_, direct_mem B r u v⟩

theorem shortest_symm (u v : V) : shortest B r u v = shortest B r v u := by
  have h : costs B r u v = costs B r v u := by
    ext x
    constructor <;> rintro ⟨c,w,hh,hx⟩ <;> exact ⟨c,w,reverse_route _ hh,hx⟩
  rw [shortest, h, shortest]

variable {r} (hr : 0 ≤ r)
include hr

theorem costs_nonneg (u v : V) (x : ℝ) (hx : x ∈ costs B r u v) : 0 ≤ x := by
  obtain ⟨c,w,h,rfl⟩ := hx
  obtain ⟨hc,hw⟩ := route_nonneg _ h
  exact add_nonneg hc (mul_nonneg hr hw)

theorem shortest_nonneg (u v : V) : 0 ≤ shortest B r u v :=
  le_csInf (costs_exist B r u v) (costs_nonneg B hr u v)

theorem shortest_le {u v : V} {x : ℝ} (hx : x ∈ costs B r u v) :
    shortest B r u v ≤ x :=
  csInf_le ⟨0, fun _ h => costs_nonneg B hr u v _ h⟩ hx

theorem shortest_direct (u v : V) : shortest B r u v ≤ allowance B r u v :=
  shortest_le B hr (direct_mem _ _ _ _)

theorem shortest_self (u : V) : shortest B r u u = 0 :=
  le_antisymm (shortest_le B hr ⟨_, _, .stay u, by ring⟩) (shortest_nonneg B hr u u)

theorem shortest_triangle (u v z : V) :
    shortest B r u z ≤ shortest B r u v + shortest B r v z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (costs_exist B r u v)
  rintro _ ⟨c,w,h,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (costs_exist B r v z)
  rintro _ ⟨d,t,k,rfl⟩
  rw [sub_le_iff_le_add']
  exact shortest_le B hr ⟨_, _, .join h k, by ring⟩

end Graft
