import LocalLaw

/-! The kernel of the first variation and the exact second-order cost. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {x : Data n} {d l : ℕ} {i : ZMod n}

def Resonant (x : Data n) (l : ℕ) : Prop := ∀ i, x (i+l) = x i

theorem shift_const {x : Data n} (h : ∀ i, x (i+1) = x i) (j : ZMod n) : x j = x 0 := by
  have he (k : ℕ) : x k = x 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ,h,ih]
  simpa only [ZMod.natCast_zmod_val] using he j.val

omit [NeZero n] in
theorem window_slide (x : Data n) (i : ZMod n) (l : ℕ) :
    window x (i+1) l - window x i l = x (i+l) - x i := by
  have h := wstep x i l
  unfold window at *
  rw [sum_range_succ'] at h
  simp only [Nat.cast_succ, Nat.cast_zero, add_zero, add_assoc, add_comm (1 : ZMod n)] at *
  linarith only [h]

theorem periodic_sum (hx : Resonant x l) (i : ZMod n) :
    (n : ℝ)*window x i l = l * ∑ j, x j := by
  have h (j) : window x (j+1) l = window x j l := by
    have h₁ := window_slide x j l
    rw [hx, sub_self] at h₁
    exact sub_eq_zero.mp h₁
  have he (j : ZMod n) : window x j l = window x 0 l :=
    shift_const (x := fun i => window x i l) h j
  have ht := total_window x l
  simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at ht
  rwa [he i]

theorem periodic_zero (hx : ∑ i, x i = 0) (hr : Resonant x l) (i : ZMod n) :
    window x i l = 0 := by
  apply mul_left_cancel₀ (npos n).ne'
  rw [periodic_sum hr, hx, mul_zero, mul_zero]

theorem slope_kernel (hx : ∑ i, x i = 0) (hp : 0 < d) (hi : Leads x d i) :
    slope x d i = 0 ↔ Resonant x (d+1) := by
  refine ⟨fun h => ?_, fun hr => by rw [slope, periodic_zero hx hr, mul_zero]⟩
  have hsum : ∑ j, slope x d j = 0 := by
    simp only [slope, ← mul_sum, total_window, hx, mul_zero]
  have hle (j) (_ : j ∈ univ) : slope x d j ≤ 0 := (hi.1 j).trans h.le
  have hzero (j) : window x j (d+1) = 0 :=
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hle).mp hsum j (mem_univ _))).resolve_left
      (show 2*(d:ℝ)*(1/n) ≠ 0 by have := npos n; positivity)
  intro j
  have hs := window_slide x j (d+1)
  rw [hzero, hzero, sub_zero] at hs
  exact sub_eq_zero.mp hs.symm

theorem periodic_residual (hx : ∑ i, x i = 0) (hr : Resonant x (d+1)) (i : ZMod n) :
    (n:ℝ)*residual x i d = ((n:ℝ)-d-1)*energy x := by
  have he : Resonant (fun j => x j ^ 2) (d+1) := fun j => congrArg (fun y => y^2) (hr j)
  have h := periodic_sum he i
  rw [Nat.cast_succ] at h
  rw [residual, periodic_zero hx hr, energy]
  linarith only [h]

theorem quadratic_law (hx : ∑ i, x i = 0) (hp : 0 < d) (hd : d < n)
    (hr : Resonant x (d+1)) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → Mesh (trial x t) ∧
      (n:ℝ)*(worst (trial x t) d - best n d) = ((n:ℝ)-d-1)*energy (dev (trial x t)) := by
  obtain ⟨i,hi⟩ := pick_leader x d
  filter_upwards [ray_law hx hp hd hi] with t ht
  intro h0
  obtain ⟨hm,he⟩ := ht h0
  refine ⟨hm, ?_⟩
  have hen : energy (dev (trial x t)) = t^2 * energy x := by
    simp only [energy, dev, trial, add_sub_cancel_left, mul_pow, mul_sum]
  rw [hen, he, (slope_kernel hx hp hi).mpr hr]
  linarith only [congrArg (fun y => t^2 * y) (periodic_residual hx hr i)]

theorem resonant_direction (h : ¬l.Coprime n) :
    ∃ x : Data n, ∑ i, x i = 0 ∧ Resonant x l ∧ x 0 = 1 := by
  let m := l.gcd n
  have hm : m ≠ 1 := h
  have h1 : (1 : ZMod m) ≠ 0 := by
    intro he
    have ht := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using he)
    exact hm (Nat.eq_one_of_dvd_one ht)
  let φ := ZMod.castHom (Nat.gcd_dvd_right l n) (ZMod m)
  have hl : φ (l : ZMod n) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.gcd_dvd_left _ _
  let u (i : ZMod n) : ℝ := if φ i = 0 then 1 else 0
  refine ⟨fun i => u i - u (i+1), ?_, ?_, ?_⟩
  · rw [sum_sub_distrib, sum_shift, sub_self]
  · intro i
    simp [u, map_add, hl]
  · simp [u, h1]

end Robust
