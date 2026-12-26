import Structure

/-!
# Edge capacities and the five classes

An edge may carry any fraction of its full mass. Positive edges define
the support. No symmetry among vertices in a class is assumed.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

def supp (A : V → V → ℝ) (x y : V) : Prop := 0 < A x y

structure Kernel (A : V → V → ℝ) : Prop where
  symm : ∀ x y, A x y = A y x
  nonneg : ∀ x y, 0 ≤ A x y
  cap : ∀ x y, A x y ≤ 1

structure Dense (w : V → ℝ) (A : V → V → ℝ) (d : ℝ) : Prop where
  prob : Prob w
  kernel : Kernel A
  free : Free (supp A)
  odd : ¬Bip (supp A)
  degree : ∀ x, d ≤ avg w (A x)

/-- Coverage of all classes is essential for the degree constraints on their masses. -/
structure RingModel (w : V → ℝ) (A : V → V → ℝ) (a : V → I) (d : ℝ) : Prop where
  prob : Prob w
  kernel : Kernel A
  degree : ∀ x, d ≤ avg w (A x)
  onto : Function.Surjective a
  shape : ∀ x y, 0 < A x y → Near (a x) (a y)

def full (a : V → I) (x y : V) : ℝ := bit (Near (a x) (a y))
def cell (a : V → I) (i : I) (x : V) : Prop := a x = i
def size (w : V → ℝ) (a : V → I) (i : I) : ℝ := mass w (cell a i)
def slack (m : I → ℝ) (d : ℝ) (i : I) : ℝ := m (nx i) + m (pv i) - d
def low (d : ℝ) : ℝ := 3*d - 1
def high (d : ℝ) : ℝ := 1 - 2*d

theorem extend (h : Dense w A d) (ht : 3 < 8*d) : ∃ a, RingModel w A a d := by
  have hs : MinDeg w (supp A) d := by
    intro x
    apply (h.degree x).trans
    apply avg_mono h.prob
    intro y
    by_cases e : 0 < A x y
    · rw [bit_true (show supp A x y from e)]
      exact h.kernel.cap _ _
    · rw [bit_false (show ¬supp A x y from e)]
      exact le_of_not_gt e
  obtain ⟨a,ha,he⟩ := five_coloring h.prob h.free h.odd hs ht
  exact ⟨a,h.prob,h.kernel,h.degree,ha,he⟩

omit [Fintype V] in
theorem full_symm (a : V → I) (x y : V) : full a x y = full a y x := by
  simp [full, near_rev (a x) (a y)]

theorem bounded_by_full (h : RingModel w A a d) (x y : V) : A x y ≤ full a x y := by
  by_cases e : 0 < A x y
  · rw [full, bit_true (h.shape _ _ e)]
    exact h.kernel.cap _ _
  · exact (le_of_not_gt e).trans (bit_nonneg _)

theorem size_total (hw : Prob w) (a : V → I) : ∑ i, size w a i = 1 := by
  unfold size mass
  rw [← avg_sum]
  simp [cell, bit_dec, avg_const hw]

theorem full_row (w : V → ℝ) (a : V → I) (x : V) :
    avg w (full a x) = size w a (nx (a x)) + size w a (pv (a x)) := by
  unfold size mass
  rw [← avg_add]
  congr 1
  funext y
  by_cases h : a y = nx (a x)
  · simp [full, cell, bit, h, next_ne_prev, Near]
  · by_cases he : a y = pv (a x) <;> simp [full, cell, bit, h, he, Near, (next_ne_prev _).symm]

theorem slack_nonneg (h : RingModel w A a d) (i : I) : 0 ≤ slack (size w a) d i := by
  obtain ⟨x,hx⟩ := h.onto i
  have he := (h.degree x).trans (avg_mono h.prob (bounded_by_full h x))
  rw [full_row, hx] at he
  exact sub_nonneg.mpr he

theorem missing_row (h : RingModel w A a d) (x : V) :
    avg w (fun y => full a x y - A x y) ≤ slack (size w a) d (a x) := by
  rw [avg_sub, full_row, slack]
  exact sub_le_sub_left (h.degree x) _

theorem mass_small (h : RingModel w A a d) (i : I) :
    size w a i ≤ high d := by
  have ht := size_total h.prob a
  rw [around _ i] at ht
  have h1 := slack_nonneg h (nx (nx i))
  have h2 := slack_nonneg h (pv (pv i))
  simp only [slack, nx_pv, pv_nx, prev_three, next_three] at h1 h2
  unfold high
  linarith

/-- The slacks of two consecutive classes fit in the excess above
the lower mass bound at both endpoints. -/
theorem adjacent_slack (h : RingModel w A a d) (i : I) :
    let m := size w a
    let t := low d + slack m d i + slack m d (nx i)
    t ≤ m i ∧ t ≤ m (nx i) := by
  dsimp only
  have ht := size_total h.prob a
  rw [around _ i] at ht
  have h1 := slack_nonneg h (pv i)
  have h2 := slack_nonneg h (nx (nx i))
  simp only [slack, nx_pv, pv_nx, next_three, low] at h1 h2 ⊢
  constructor <;> linarith

theorem mass_large (h : RingModel w A a d) (i : I) :
    low d ≤ size w a i := by
  have he := (adjacent_slack h i).1
  linarith [slack_nonneg h i, slack_nonneg h (nx i)]

theorem degree_limit (h : RingModel w A a d) : 5*d ≤ 2 := by
  have h1 := mass_large h 0
  have h2 := mass_small h 0
  unfold low high at *
  linarith

end
end OddCut
