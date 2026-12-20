import Sides

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem even_gap {m p q u v z : ℕ} (hm : 4 ≤ m) (hpq : m ≤ p + 1 + (q + 1))
    (hu : m = p + 1 + u) (hv : m = q + 1 + v)
    (h : z + m * (u * p) + m * (v * q) ≤ m * m * (3 + u + v)) :
    z < bound m 2 := by
  have id : bound m 2 + (m + 3) = m * m * (m + 3) := by
    unfold bound
    have a : m + 2 - 1 = m + 1 := by omega
    rw [a]
    have b : m - 1 + 1 = m := by omega
    nlinarith [congrArg (fun r => r * (m + 1) * (m + 3)) b]
  by_cases he : m = p + 1 + (q + 1)
  · have up : 1 ≤ u := by omega
    have vp : 1 ≤ v := by omega
    have loss : m + 3 < m * (u * p) + m * (v * q) := by
      have x : m * (1 * p) ≤ m * (u * p) := by gcongr
      have y : m * (1 * q) ≤ m * (v * q) := by gcongr
      nlinarith [congrArg (fun r => m * r) he]
    rw [show 3 + u + v = m + 3 by omega] at h
    omega
  have bad : 3 + u + v ≤ m + 2 := by omega
  have small := Nat.mul_le_mul_left (m * m) bad
  have zz : z ≤ m * m * (m + 2) := by omega
  nlinarith

theorem sharp_side {m r s t p q u v z : ℕ} (hm : 4 ≤ m) (hr : 1 ≤ r)
    (hpq : m ≤ p + 1 + (q + 1)) (hs : s + 1 = m + r) (ht : t + 1 = m)
    (hu : s = p + 1 + u) (hv : t = q + 1 + v)
    (h : z + t * (u * p) + s * (v * q) ≤ s * t * (3 + u + v)) :
    z ≤ bound m r ∧ (z = bound m r → p = 0 ∧ v = 0) := by
  have id : bound m r = s * t * (m + r + 1) := by
    unfold bound
    rw [show m - 1 = t by omega, show m + r - 1 = s by omega,mul_comm t s]
  have le : 3 + u + v ≤ m + r + 1 := by omega
  have mt := Nat.mul_le_mul_left (s * t) le
  rw [id]
  refine ⟨by omega, fun eq => ?_⟩
  have ec : 3 + u + v = m + r + 1 := by
    by_contra ne
    have pos : 0 < s * t := Nat.mul_pos (by omega) (by omega)
    have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne le ne) pos
    omega
  have pa : p = 0 := by
    by_contra hn
    have pos : 0 < t * (u * p) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  exact ⟨pa, by omega⟩

variable {A B : Finset V}

theorem upper [Nontrivial V] {m r : ℕ} (hm : 4 ≤ m) (hr : r = 1 ∨ r = 2)
    (hn : Fintype.card V = 2 * m + r) (h : G.IsTree) (mat : hasMatching G m)
    (ht : cut G A B) (ord : #A ≤ #B) :
    ZC2 G ≤ bound m r ∧ (ZC2 G = bound m r →
      #A = m ∧ #B = m + r ∧ #(core G A) = 1 ∧ #(core G B) = m - 1) := by
  let s := ∑ x ∈ A, excess G x
  let t := ∑ x ∈ B, excess G x
  let p := #(core G A) - 1
  let q := #(core G B) - 1
  have sc : s + 1 = #B := sum_excess h ht
  have tc : t + 1 = #A := sum_excess h (cut_swap ht)
  have tot := cut_card ht
  have ma := matching_left mat ht
  have pc : #(core G A) = p + 1 := (Nat.sub_add_cancel
    (core_pos G A (show 0 < s by omega))).symm
  have qc : #(core G B) = q + 1 := (Nat.sub_add_cancel
    (core_pos G B (show 0 < t by omega))).symm
  have hpq := matching_core mat ht h (by omega)
  rw [pc,qc] at hpq
  have hu : s = p + 1 + (s - (p + 1)) := by
    have : #(core G A) ≤ s := core_size G A
    omega
  have hv : t = q + 1 + (t - (q + 1)) := by
    have : #(core G B) ≤ t := core_size G B
    omega
  have loss := moment_loss h ht rfl rfl pc qc hu hv
  by_cases side : #A = m
  · have sub := sharp_side (r := r) hm (by omega) hpq (by omega) (by omega) hu hv loss
    exact ⟨sub.1, fun eq => by have := sub.2 eq; omega⟩
  · have rr : r = 2 := by omega
    have sm : s = m := by omega
    have tm : t = m := by omega
    change ZC2 G + t * ((s - (p + 1)) * p) + s * ((t - (q + 1)) * q) ≤
      s * t * (3 + (s - (p + 1)) + (t - (q + 1))) at loss
    rw [sm,tm] at loss
    rw [sm] at hu
    rw [tm] at hv
    rw [rr]
    have strict := even_gap hm hpq hu hv loss
    exact ⟨strict.le, fun e => (strict.ne e).elim⟩

end Zagreb
