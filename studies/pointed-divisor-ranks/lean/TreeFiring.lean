import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The unweighted integral Laplacian, its image on trees, and the converse
via energy after deleting one edge.
-/

open Finset SimpleGraph

namespace Bundle

variable {V : Type} [Fintype V]

/-- Positive Laplacian of a simple graph. -/
noncomputable def lap (G : SimpleGraph V) (f : V → ℤ) (i : V) : ℤ := by
  classical
  exact ∑ j, if G.Adj i j then f i - f j else 0

theorem lap_sum (G : SimpleGraph V) (f : V → ℤ) : ∑ i, lap G f i = 0 := by
  classical
  have h : ∑ i, lap G f i = -(∑ i, lap G f i) := by
    unfold lap
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp [hij, hij.symm]
    · simp [hij, mt Adj.symm hij]
  omega

theorem lap_add (G : SimpleGraph V) (f g : V → ℤ) :
    lap G (f + g) = lap G f + lap G g := by
  classical
  funext i
  simp only [Pi.add_apply, lap, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> omega

theorem lap_sub (G : SimpleGraph V) (f g : V → ℤ) :
    lap G (f - g) = lap G f - lap G g := by
  classical
  funext i
  simp only [Pi.sub_apply, lap, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> omega

theorem lap_scale (G : SimpleGraph V) (z : ℤ) (f : V → ℤ) (i : V) :
    lap G (fun j => z * f j) i = z * lap G f i := by
  classical
  unfold lap
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> ring

variable {G : SimpleGraph V} {a b : V}

/-- Send a signed amount from `b` to `a`. -/
def send [DecidableEq V] (a b : V) (z : ℤ) (i : V) : ℤ :=
  (if i = a then z else 0) - (if i = b then z else 0)

theorem lap_edge [DecidableEq V] (hab : G.Adj a b) (f : V → ℤ) (i : V) :
    lap G f i = lap (G.deleteEdges {s(a,b)}) f i + send a b (f a - f b) i := by
  classical
  have h : ∀ j, (if G.Adj i j then f i - f j else 0) =
      (if (G.deleteEdges {s(a,b)}).Adj i j then f i - f j else 0) +
      ((if j = b then (if i = a then f a - f b else 0) else 0) -
       (if j = a then (if i = b then f a - f b else 0) else 0)) := by
    intro j
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have hba := hab.symm
    have hn := hab.ne
    grind
  unfold lap
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib]
  simp [send]

/-- Firing an entire side of a bridge realizes a pure endpoint transfer. -/
theorem bridge_send [DecidableEq V] (hab : G.Adj a b) (hb : G.IsBridge s(a,b)) (z : ℤ) :
    ∃ f, lap G f = send a b z := by
  classical
  let H := G.deleteEdges {s(a,b)}
  let f : V → ℤ := fun i => if H.Reachable a i then z else 0
  have hf : ∀ i, lap H f i = 0 := by
    intro i
    apply sum_eq_zero
    intro j _
    split
    next h =>
      have hi : H.Reachable a i ↔ H.Reachable a j :=
        ⟨fun e => e.trans h.reachable, fun e => e.trans h.symm.reachable⟩
      simp [f, hi]
    next => rfl
  have ha : f a = z := by simp [f]
  have hnb : ¬ H.Reachable a b := isBridge_iff.mp hb
  have hx : f b = 0 := by simp [f, hnb]
  refine ⟨f, ?_⟩
  funext i
  rw [lap_edge hab, ha, hx, sub_zero, hf, zero_add]

theorem walk_send [DecidableEq V] (hG : G.IsAcyclic) (p : G.Walk a b) (z : ℤ) :
    ∃ f, lap G f = send a b z := by
  induction p with
  | nil =>
    refine ⟨0, ?_⟩
    funext i
    simp [lap, send]
  | cons h _ ih =>
    obtain ⟨f, hf⟩ := bridge_send h (isAcyclic_iff_forall_adj_isBridge.mp hG h) z
    obtain ⟨g, hg⟩ := ih
    refine ⟨f + g, ?_⟩
    rw [lap_add, hf, hg]
    funext i
    simp only [Pi.add_apply, send]
    omega

theorem lap_sum_fun (G : SimpleGraph V) (f : V → V → ℤ) :
    lap G (∑ i, f i) = ∑ i, lap G (f i) := by
  classical
  suffices ∀ s : Finset V, lap G (∑ i ∈ s, f i) = ∑ i ∈ s, lap G (f i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => ext i; simp [lap]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, lap_add, ih]

theorem lap_of_swaps [DecidableEq V] (G : SimpleGraph V) (w : V)
    (h : ∀ i : V, ∃ f, lap G f = (fun j => (if j = i then 1 else 0) - (if j = w then 1 else 0)))
    (z : V → ℤ) (hz : ∑ i, z i = 0) : ∃ f, lap G f = z := by
  choose f hf using h
  refine ⟨∑ i, (fun j => z i * f i j), ?_⟩
  rw [lap_sum_fun]
  funext j
  rw [Finset.sum_apply]
  simp only [lap_scale, hf, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  by_cases hj : j = w <;> simp [hj, hz]

/-- On a tree every degree-zero divisor is principal over the integers. -/
theorem tree_lap (hG : G.IsTree) (z : V → ℤ) (hz : ∑ i, z i = 0) :
    ∃ f, lap G f = z := by
  classical
  obtain ⟨a⟩ := hG.connected.nonempty
  refine lap_of_swaps G a ?_ z hz
  intro b
  obtain ⟨p⟩ := hG.connected b a
  exact walk_send hG.isAcyclic p 1

open scoped Classical

/-- Sum over ordered pairs, so each edge contributes twice. -/
theorem lap_energy (G : SimpleGraph V) (f : V → ℤ) :
    (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) =
    2 * (∑ i, f i * lap G f i) := by
  let E : V → V → ℤ := fun i j => f i * (if G.Adj i j then f i - f j else 0)
  have h : (∑ i, f i * lap G f i) = ∑ i, ∑ j, E i j := by simp [lap, mul_sum, E]
  have h' : (∑ i, ∑ j, E i j) = ∑ i, ∑ j, E j i := sum_comm
  rw [h, two_mul]
  conv_rhs => rhs; rw [h']
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · simp [e, e.symm, E]
    ring
  · simp [e, mt Adj.symm e, E]

theorem eq_of_energy_nonpos (G : SimpleGraph V) (f : V → ℤ)
    (h : ∑ i, f i * lap G f i ≤ 0) (i j : V) (e : G.Adj i j) : f i = f j := by
  let S : V → V → ℤ := fun u v => if G.Adj u v then (f u - f v)^2 else 0
  have hS : ∀ u v, 0 ≤ S u v := by intro u v; unfold S; split <;> simp [sq_nonneg]
  have hh : S i j ≤ ∑ u, ∑ v, S u v := calc
    S i j ≤ ∑ v, S i v := single_le_sum (f := S i) (fun k _ => hS i k) (mem_univ j)
    _ ≤ ∑ u, ∑ v, S u v :=
      single_le_sum (f := fun u => ∑ v, S u v)
        (fun u _ => sum_nonneg fun v _ => hS u v) (mem_univ i)
  unfold S at hh
  rw [lap_energy, ite_eq_left e] at hh
  nlinarith

theorem lap_send_dot [DecidableEq V] (f : V → ℤ) (a b : V) (z : ℤ) :
    (∑ i, f i * send a b z i) = (f a - f b) * z := by
  simp [send, mul_sub, mul_ite, sum_sub_distrib, sub_mul]

/-- The endpoints of an edge can trade one chip exactly only across a bridge. -/
theorem bridge_of_send [DecidableEq V] (hab : G.Adj a b) (f : V → ℤ)
    (hf : lap G f = send a b 1) : G.IsBridge s(a,b) := by
  let H := G.deleteEdges {s(a,b)}
  let d := f a - f b
  have h : lap H f = send a b (1 - d) := by
    funext i
    have he := lap_edge hab f i
    rw [hf] at he
    change lap H f i = _
    unfold H d send at *
    split_ifs at * <;> omega
  have hE : ∑ i, f i * lap H f i ≤ 0 := by
    rw [h, lap_send_dot]
    change d * (1 - d) ≤ 0
    rcases le_or_gt d 0 with h0 | h0
    · exact mul_nonpos_of_nonpos_of_nonneg h0 (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have he := eq_of_energy_nonpos H f hE
  have hzero : lap H f a = 0 := by
    apply sum_eq_zero
    intro j _
    split
    next hj => exact sub_eq_zero.mpr (he _ _ hj)
    next => rfl
  rw [h] at hzero
  simp [send, hab.ne, d] at hzero
  have hp : ∀ i j, H.Reachable i j → f i = f j := by
    rintro i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons e _ ih => exact (he _ _ e).trans ih
  rw [isBridge_iff]
  intro hr
  have := hp a b hr
  omega

/-- Surjectivity onto the integral degree-zero divisors detects trees. -/
theorem lap_tree (hG : G.Connected)
    (h : ∀ z : V → ℤ, (∑ i, z i) = 0 → ∃ f, lap G f = z) : G.IsTree := by
  refine ⟨hG, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro a b hab
  obtain ⟨f, hf⟩ := h (send a b 1) (by simp [send, sum_sub_distrib])
  exact bridge_of_send hab f hf

end Bundle
