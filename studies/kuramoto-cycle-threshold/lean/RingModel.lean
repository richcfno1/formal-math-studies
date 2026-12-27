import Reversal

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def edge (z : Fin n → ℝ) (i : Fin n) := z (finRotate n i) - z i

def net (y : Fin n → ℝ) (i : Fin n) := y ((finRotate n).symm i) - y i

def Primitive (u : Fin n → ℝ) (i : Fin n) :=
  ∑ j ∈ range i.val, if h : j < n then u ⟨j,h⟩ else 0

def Cohesive (s : ℝ) (ω : Fin n → ℝ) :=
  ∃ θ : Fin n → ℝ, (∀ i, |edge θ i| ≤ arcsin s) ∧
    net (fun i => sin (edge θ i)) = ω

def LinearBox (r : ℝ) (ω : Fin n → ℝ) :=
  ∃ θ : Fin n → ℝ, (∀ i, |edge θ i| ≤ r) ∧ net (edge θ) = ω

def Guaranteed (n : ℕ) (s r : ℝ) :=
  ∀ ω : Fin n → ℝ, LinearBox r ω → Cohesive s ω

theorem edge_sum (θ : Fin n → ℝ) : ∑ i, edge θ i = 0 := by
  unfold edge
  rw [sum_sub_distrib, Equiv.sum_comp, sub_self]

theorem net_sum (x : Fin n → ℝ) : ∑ i, net x i = 0 := by
  unfold net
  rw [sum_sub_distrib, Equiv.sum_comp, sub_self]

theorem primitive_edge (h : (∑ i, x i) = 0) : edge (Primitive x) = x := by
  cases n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n =>
    funext i
    unfold edge Primitive
    rw [finRotate_apply, Fin.val_add_one]
    split
    next he =>
      subst i
      rw [sum_fin_eq_sum_range, sum_range_succ, dite_eq_left (Nat.lt_succ_self n)] at h
      rw [range_zero, sum_empty, Fin.val_last]
      exact sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)
    next _ =>
      rw [sum_range_succ, dite_eq_left i.isLt]
      simp

theorem constant_of_step (v : Fin n → ℝ) (h : ∀ i, v (finRotate n i) = v i) :
    ∃ c, ∀ i, v i = c := by
  cases n with
  | zero => exact ⟨0, (fun i => Fin.elim0 i)⟩
  | succ n =>
    refine ⟨v 0,fun i => ?_⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, h, ih]

theorem net_iff (u v : Fin n → ℝ) :
    net u = net v ↔ ∃ c, ∀ i, u i = v i + c := by
  constructor
  · intro h
    have he (i) := congrFun h (finRotate n i)
    simp only [net,Equiv.symm_apply_apply] at he
    obtain ⟨c,hc⟩ := constant_of_step (fun i => u i - v i)
      (fun i => by linarith only [he i])
    exact ⟨c,fun i => by linarith only [hc i]⟩
  · rintro ⟨c,hc⟩
    funext i
    unfold net
    rw [hc,hc]
    ring

theorem zero_mean_unique {y : Fin n → ℝ} (hu : ∑ i, x i = 0) (hv : ∑ i, y i = 0)
    (he : net x = net y) : x = y := by
  obtain ⟨c,hc⟩ := (net_iff _ _).mp he
  funext i
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  have hz : (n : ℝ)*c = 0 := by
    simpa only [hc, sum_add_distrib, hv, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      zero_add] using hu
  rw [hc, (mul_eq_zero.mp hz).resolve_left hn, add_zero]

theorem locked_equiv : Locked s x 0 ↔ Cohesive s (net x) := by
  constructor
  · rintro ⟨u,hu,hm,hc⟩
    refine ⟨Primitive u, ?_⟩
    rw [primitive_edge hm]
    exact ⟨hu,(net_iff _ _).mpr hc⟩
  · rintro ⟨θ,hθ,he⟩
    exact ⟨edge θ,hθ,edge_sum θ,(net_iff _ _).mp he⟩

theorem guarantee_equiv : Guaranteed n s r ↔ Robust n s r 0 := by
  constructor
  · intro h y hy
    apply locked_equiv.mpr
    apply h
    refine ⟨Primitive y,?_⟩
    rw [primitive_edge hy.1]
    exact ⟨hy.2,rfl⟩
  · rintro h _ ⟨θ,hθ,rfl⟩
    exact locked_equiv.mp (h _ ⟨edge_sum θ,hθ⟩)

theorem phase_unique {θ φ : Fin n → ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : ∀ i, |edge θ i| ≤ arcsin s) (hb : ∀ i, |edge φ i| ≤ arcsin s)
    (he : net (fun i => sin (edge θ i)) = net (fun i => sin (edge φ i))) :
    ∃ c, ∀ i, θ i = φ i + c := by
  have hu : State s (fun i => sin (edge φ i)) 0 (edge θ) :=
    ⟨ha,edge_sum θ,(net_iff _ _).mp he⟩
  have hv : State s (fun i => sin (edge φ i)) 0 (edge φ) :=
    ⟨hb,edge_sum φ,0,fun i => (add_zero _).symm⟩
  have h := state_unique hs hs' hu hv
  obtain ⟨c,hc⟩ := constant_of_step (fun i => θ i - φ i) (fun i => by
    have hi := congrFun h i
    unfold edge at hi
    linarith only [hi])
  exact ⟨c,fun i => by linarith only [hc i]⟩

end PhaseLock
