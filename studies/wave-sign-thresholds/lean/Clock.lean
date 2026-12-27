import Aperture
import Mathlib.Tactic.FinCases

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

abbrev Time := Bool × Bool
abbrev Point := Time × Bool

def clock : Equiv.Perm Time where
  toFun t := (t.2,!t.1)
  invFun t := (!t.2,t.1)
  left_inv t := by simp
  right_inv t := by simp

abbrev t0 : Time := (false,false)
abbrev t1 : Time := (false,true)
abbrev t2 : Time := (true,true)
abbrev t3 : Time := (true,false)

def active (d : Prop) (t : Time) := (t = t0 ∧ d) ∨ t = t2

def demo (R : ℝ) (d : Prop) := cylinder clock
  (fun i => if i.1 = t0 ∧ i.2 = false then R else 1)
  (fun i => if i.1 = t2 ∧ i.2 = false then R+1 else 1)
  (fun t i j => active d t ∧ i ≠ j)
  (fun _ _ _ h => ⟨h.1,h.2.symm⟩)

def opposite (i : Point) : Point := (i.1,!i.2)

def sensors (i : Point) :=
  (i.2 = false ∧ (i.1 = t0 ∨ i.1 = t2)) ∨
  (i.2 = true ∧ (i.1 = t1 ∨ i.1 = t3))

theorem other (i : Point) (b : Bool) (h : i.2 ≠ b) : b = !i.2 := by
  cases b <;> cases h0 : i.2 <;> simp_all

theorem slice (R : ℝ) (d : Prop) (x : Point → ℝ) (i : Point) (w : Point → ℝ) :
    (∑ j, w j * spatial (demo R d) x i j) =
      if active d i.1 then w (opposite i) * x (opposite i) else 0 := by
  rw [sum_eq_single (opposite i)]
  · cases h : i.2 <;> simp [spatial,demo,cylinder,opposite,h,mul_ite]
  · intro j _ hj
    have he : ¬ (demo R d).adjacent i j := by
      intro he
      exact hj (Prod.ext he.1.symm (other i _ he.2.2))
    simp [spatial,he]
  · simp

theorem equations {R : ℝ} {d : Prop} {x : Point → ℝ} {M : Medium Point}
    (hs : Silent sensors x) (h : Solves (demo R d) M x) :
    R*x (t3,false) + x (t1,false) =
      (if d then M.weight (t0,false) (t0,true) else 0)*x (t0,true) ∧
    x (t1,false)+(R+1)*x (t3,false) =
      M.weight (t2,false) (t2,true)*x (t2,true) ∧
    x (t2,true) = -x (t0,true) := by
  have eq (i : Point) (hi : sensors i) :
      temporal (demo R d) x i =
        if active d i.1 then M.weight i (opposite i) * x (opposite i) else 0 := by
    rw [h i,hs.2 _ hi, mul_zero, zero_add,slice]
  have e0 := eq (t0,false) (by simp [sensors])
  have e1 := eq (t1,true) (by simp [sensors])
  have e2 := eq (t2,false) (by simp [sensors])
  simp [temporal, demo, cylinder, clock, active, opposite, t0,t1,t2] at e0 e1 e2
  refine ⟨?_,e2,?_⟩
  · simpa [t0,t1,t3,ite_mul] using e0
  · exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e1)


theorem live_pair {x : Point → ℝ} (hs : Silent sensors x) (hc : x (t0,true) = 0)
    (ha : x (t1,false) = 0) (hb : x (t3,false) = 0) (hd : x (t2,true) = 0) : False := by
  obtain ⟨⟨⟨⟨i,j⟩,k⟩,h⟩,z⟩ := hs
  apply h
  cases i <;> cases j <;> cases k <;>
    first | exact ha | exact hb | exact hc | exact hd | (apply z; simp [sensors,t0,t1,t2,t3])

theorem ratio {R a b c u v : ℝ} (hr : 1 ≤ R) (hu : 0 ≤ u)
    (hv : 0 < v) (hc : c ≠ 0)
    (ha : R*b+a = u*c) (he : a+(R+1)*b = v*(-c)) :
    b ≠ 0 ∧ |a| = (R + u/(u+v))*|b| := by
  have hp : 0 < u+v := by linarith
  have hb : b = -(u+v)*c := by linarith
  have e : a = -(R + u/(u+v))*b := by
    rw [hb]
    field_simp
    nlinarith [congrArg (fun x => x*(u+v)) ha]
  refine ⟨by rw [hb]; exact mul_ne_zero (neg_ne_zero.mpr hp.ne') hc, ?_⟩
  have h0 : 0 ≤ R := by linarith
  rw [e, abs_mul, abs_neg, abs_of_nonneg (add_nonneg h0 (div_nonneg hu hp.le))]

theorem unavoidable {R H : ℝ} {d : Prop} (hr : 1 ≤ R)
    (h : Fails (demo R d) sensors H) : cmp d R H := by
  obtain ⟨x,hs,hd,M,h⟩ := h
  obtain ⟨e0,e2,e1⟩ := equations hs h
  rw [e1] at e2
  have hc : x (t0,true) ≠ 0 := by
    intro hc
    rw [hc,mul_zero] at e0
    rw [hc,neg_zero,mul_zero] at e2
    have hb : x (t3,false) = 0 := by linarith
    rw [hb,mul_zero,zero_add] at e0
    exact live_pair hs hc e0 hb (by rw [e1,hc,neg_zero])
  let u := if d then M.weight (t0,false) (t0,true) else 0
  have hu : 0 ≤ u := by unfold u; split; exact (M.pos _ _).le; exact le_rfl
  have hv := M.pos (t2,false) (t2,true)
  obtain ⟨hb,hratio⟩ := ratio hr hu hv hc e0 e2
  have hh := hd (t3,false) (t1,false) hb
  rw [hratio] at hh
  have le := (mul_le_mul_iff_left₀ (abs_pos.mpr hb)).mp hh
  have hn := add_pos_of_nonneg_of_pos hu hv
  refine ⟨le_trans (le_add_of_nonneg_right (div_nonneg hu hn.le)) le,?_⟩
  intro hopen
  have hp : 0 < u := by unfold u; rw [ite_eq_left hopen]; exact M.pos _ _
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos hp hn)) le

end WaveGain
