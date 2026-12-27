import Cuts

/-! Missing capacity is counted once per undirected edge. A zero total
implies exact completeness because every vertex has positive mass. -/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

def hole (w : V → ℝ) (A : V → V → ℝ) (a : V → I) (i : I) : ℝ :=
  size w a i * size w a (nx i) - joint w A a i (nx i)

def missing (w : V → ℝ) (A : V → V → ℝ) (a : V → I) : ℝ :=
  ∑ i, hole w A a i

theorem hole_pos (h : RingModel w A a d) (i : I) : 0 ≤ hole w A a i :=
  sub_nonneg.mpr (link_cap h.prob h.kernel.cap _ _)

theorem missing_pos (h : RingModel w A a d) : 0 ≤ missing w A a :=
  sum_nonneg fun _ _ => hole_pos h _

theorem hole_left (h : RingModel w A a d) (i : I) :
    hole w A a i ≤ high d * slack (size w a) d i := by
  have h1 := link_floor h (near_next i) (P := cell a i) (Q := cell a (nx i))
    (fun _ e => e) (fun _ e => e)
  have h2 := mul_le_mul_of_nonneg_right (mass_small h i) (slack_nonneg h i)
  unfold hole joint size at *
  linarith

theorem hole_right (h : RingModel w A a d) (i : I) :
    hole w A a i ≤ high d * slack (size w a) d (nx i) := by
  have h1 := link_floor h ((near_rev _ _).mp (near_next i))
    (P := cell a (nx i)) (Q := cell a i) (fun _ e => e) (fun _ e => e)
  rw [link_rev w h.kernel.symm] at h1
  have h2 := mul_le_mul_of_nonneg_right (mass_small h (nx i)) (slack_nonneg h (nx i))
  unfold hole joint size at *
  linarith

theorem no_holes (h : RingModel w A a d) : missing w A a = 0 ↔ A = full a := by
  constructor
  · intro he
    have hall (i : I) (x y : V) (hx : a x = i) (hy : a y = nx i) : A x y = 1 := by
      have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => hole_pos h k)).mp he
        i (mem_univ _)
      exact link_exact h.prob h.kernel.cap (P := cell a i) (Q := cell a (nx i))
        (sub_eq_zero.mp hz).symm hx hy
    funext x y
    by_cases hn : Near (a x) (a y)
    · rw [full, bit_true hn]
      rcases hn with hn | hn
      · exact hall _ _ _ rfl hn
      · rw [h.kernel.symm]
        exact hall _ _ _ rfl (by rw [hn, nx_pv])
    · exact le_antisymm (bounded_by_full h x y)
        (by rw [full, bit_false hn]; exact h.kernel.nonneg _ _)
  · intro he
    subst A
    exact sum_eq_zero fun i _ => sub_eq_zero.mpr
      (full_link h.prob (near_next i) (P := cell a i) (Q := cell a (nx i))
        (fun _ e => e) (fun _ e => e)).symm

/-- Every join has an endpoint away from the class opposite the pair.
Choosing such endpoints bounds the sum by the total excess mass of the pair. -/
theorem holes_by_pair (h : RingModel w A a d) (i : I) :
    missing w A a ≤ high d * (size w a i + size w a (nx i) - 2*low d) := by
  have ht := size_total h.prob a
  rw [around _ i] at ht
  have he : size w a i + size w a (nx i) - 2*low d =
      2*slack (size w a) d i + 2*slack (size w a) d (nx i) +
      slack (size w a) d (pv i) + slack (size w a) d (nx (nx i)) := by
    simp only [slack, low, pv_nx, nx_pv, next_three]
    linarith
  have h0 : 0 ≤ high d := (mass_nonneg h.prob (cell a i)).trans (mass_small h i)
  have h1 := hole_left h i
  have h2 := hole_left h (nx i)
  have h3 := hole_right h (pv i)
  have h4 := hole_left h (nx (nx i))
  have h5 := hole_right h (pv (pv i))
  rw [nx_pv] at h3 h5
  rw [missing, around _ i, he]
  linarith [mul_nonneg h0 (slack_nonneg h (nx i))]

end
end OddCut
