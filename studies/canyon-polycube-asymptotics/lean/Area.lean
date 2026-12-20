import Strips

open Finset
namespace Canyon


def trim (x : Line) := x.sum - peak x

theorem trim_step (a : ℕ) (x : Line) :
    trim (a::x) = if peak x ≤ a then x.sum else a + trim x := by
  simp only [trim,peak,List.sum_cons]
  have := peak_le_sum x
  split <;> omega

theorem cap_extra {x : Line} {a : ℕ} (p : pos x) (e : 1 ≤ a) (h : a ≤ peak x) :
    a + (x.length-1) ≤ cap a x := by
  induction x with
  | nil => simp [peak] at h; omega
  | cons b x ih =>
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp p
    rw [peak] at h
    rw [List.length_cons,Nat.add_sub_cancel,show cap a (b::x) = min a b + cap a x by rfl]
    rcases le_max_iff.mp h with t|t
    · rw [min_eq_left t]
      exact Nat.add_le_add_left (cap_low e r) _
    have k := ih r t
    omega

theorem extra_sum {x y : Line} (p : pos x) (q : pos y) (h : peak x ≤ peak y) :
    x.sum + x.length * (y.length-1) ≤ vol x y := by
  induction x with
  | nil => simp [vol]
  | cons a x ih =>
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp p
    rw [peak,max_le_iff] at h
    have u := ih r h.2
    have t := cap_extra q g h.1
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,show vol (a::x) y = cap a y + vol x y by rfl]
    omega

theorem broad_bound {x y : Line} (p : pos x) (q : pos y)
    (e : x ≠ []) (h : peak x = peak y) :
    trim x + y.sum + (x.length-1)*(y.length-1) ≤ vol x y := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp p
    rw [peak] at h
    rw [List.length_cons,Nat.add_sub_cancel,show vol (a::x) y = cap a y + vol x y by rfl,trim_step]
    split
    next d =>
      rw [max_eq_left d] at h
      rw [cap_full h.ge]
      have := extra_sum r q (d.trans h.le)
      omega
    next d =>
      have hv : x ≠ [] := by intro hx; simp [hx,peak] at d
      have hl := List.length_pos_iff.mpr hv
      rw [max_eq_right (by omega)] at h
      have t := ih r hv h
      have u := cap_extra q g (by omega)
      rw [show x.length*(y.length-1) = (x.length-1)*(y.length-1)+(y.length-1) by
        rw [← Nat.succ_mul,show (x.length-1).succ = x.length by omega]]
      omega

theorem single_vol (x : Line) : vol [peak x] x = cost 0 x := by
  simp only [vol,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    cap_full le_rfl,cost_eq]
  induction x <;> simp_all [cap]

theorem double_vol (x : Line) (l : ℕ) :
    vol [peak x,l] x = cost l x ∧ vol [l,peak x] x = cost l x := by
  simp only [vol,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cost_eq]
  rw [cap_full (l:=peak x) le_rfl]
  omega

end Canyon
