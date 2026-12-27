import Plan
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype V] (G : Fabric I V)

def portion (z : Plan I) (a v : V) := z (G.group a) (G.group v) * G.weight v

/-- One fraction for every relay v, used on both arcs a → v → b. -/
def twoHop (z : Plan I) (d : Demand V) : Flow V := fun a b u v =>
  d a b * (delta a u * portion G z a v + delta b v * portion G z b u)

variable {z : Plan I} {Q : Quota I} {d : Demand V}

/-- A hose constraint combines both directions at each port. -/
def Hose (d : Demand V) :=
  (∀ a b, 0 ≤ d a b) ∧ (∀ a b, d a b ≠ 0 → forbidden G a b) ∧
  ∀ a, ∑ b, (d a b + d b a) ≤ G.rate (G.group a)*G.weight a

theorem fits (hd : Admissible G d) : Hose G d :=
  ⟨hd.1,hd.2.1,fun a => (hd.2.2 a).le⟩

theorem active_rate (hd : Hose G d) {a b : V} (h : d a b ≠ 0) :
    0 < G.rate (G.group a) := by
  have hp : 0 < d a b + d b a :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hd.1 a b) (Ne.symm h)) (hd.1 b a)
  apply pos_of_mul_pos_left _ (G.pos a).le
  apply lt_of_lt_of_le _ (hd.2.2 a)
  exact hp.trans_le (single_le_sum (f := fun u => d a u + d u a)
    (fun u _ => add_nonneg (hd.1 a u) (hd.1 u a)) (mem_univ b))

theorem on_link (z : Plan I) (d : Demand V) (u v : V) :
    (∑ a, ∑ b, twoHop G z d a b u v) =
    (∑ b, d u b)*portion G z u v + (∑ a, d a v)*portion G z v u := by
  simp only [twoHop,delta,ite_mul,one_mul,zero_mul,mul_add,mul_ite,mul_zero,sum_add_distrib]
  rw [sum_comm (f := fun a b => if u = a then d a b * portion G z a v else 0)]
  simp [sum_mul]

theorem utilization (hd : Admissible G d) (z : Plan I) (u v : V) :
    load (twoHop G z d) u v =
      (G.rate (G.group u)*z (G.group u) (G.group v) +
       G.rate (G.group v)*z (G.group v) (G.group u)) * G.weight u * G.weight v := by
  simp only [load,incident,sum_add_distrib]
  rw [on_link,on_link]
  have h1 := hd.2.2 u
  have h2 := hd.2.2 v
  rw [sum_add_distrib] at h1 h2
  unfold portion
  linear_combination z (G.group u) (G.group v)*G.weight v*h1 +
    z (G.group v) (G.group u)*G.weight u*h2

variable [Fintype I]

theorem outgoing (hz : Safe G Q z) (a : V) (ha : 0 < G.rate (G.group a)) :
    (∑ v, portion G z a v) = 1 := by
  have h := hz.row _ ha
  simp only [mass,mul_sum] at h
  rw [group_sum G] at h
  exact h

theorem flow_balance (hz : Safe G Q z) (hd : Hose G d) (a b u : V) :
    (∑ v, (twoHop G z d a b u v - twoHop G z d a b v u)) =
      d a b*(delta a u-delta b u) := by
  by_cases hn : d a b = 0
  · simp [twoHop,hn]
  have ha := active_rate G hd hn
  have eq := (hd.2.1 _ _ hn).1
  have hb : 0 < G.rate (G.group b) := by rw [← eq]; exact ha
  have ho (v : V) : portion G z a v = portion G z b v := by simp [portion,eq]
  have one (i : V) : ∑ v, delta i v = 1 := by simp [delta]
  simp only [twoHop,← mul_sub,← mul_sum,sum_sub_distrib,sum_add_distrib,← sum_mul]
  rw [one,one,outgoing G hz a ha,outgoing G hz b hb,ho]
  ring

theorem route (hz : Safe G Q z) (hd : Hose G d) :
    Routes G Q d (twoHop G z d) := by
  constructor
  · intro a b u v
    have pd (x y : V) : 0 ≤ delta x y := by unfold delta; split <;> norm_num
    have pp (x y : V) : 0 ≤ portion G z x y := mul_nonneg (hz.pos _ _) (G.pos _).le
    exact mul_nonneg (hd.1 _ _) (add_nonneg (mul_nonneg (pd _ _) (pp _ _))
      (mul_nonneg (pd _ _) (pp _ _)))
  · exact flow_balance G hz hd
  · intro u v h a b
    have e : G.group u = G.group v := h.1
    unfold twoHop delta
    split_ifs <;> subst_vars <;> simp [portion,e,hz.diag]
  · intro u v _
    have e :
        load (twoHop G z d) u v =
        (∑ b, (d u b + d b u))*portion G z u v +
        (∑ b, (d v b + d b v))*portion G z v u := by
      simp only [load,incident,sum_add_distrib]
      rw [on_link,on_link]
      ring
    rw [e]
    have pp (x y : V) : 0 ≤ portion G z x y := mul_nonneg (hz.pos _ _) (G.pos _).le
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (hd.2.2 u) (pp _ _))
      (mul_le_mul_of_nonneg_right (hd.2.2 v) (pp _ _)))
    unfold portion
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz.limits _ _)
      (G.pos u).le) (G.pos v).le using 1
    ring

end Relay
