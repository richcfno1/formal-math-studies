import Model

/-! Integrate an edge kernel over arbitrary rectangles of vertices. -/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}
    {P Q : V → Prop} {i j : I}

/-- Directed mass, without the factor one half. -/
def link (w : V → ℝ) (A : V → V → ℝ) (P Q : V → Prop) : ℝ :=
  avg w fun x => bit (P x) * avg w (fun y => bit (Q y) * A x y)

theorem avg_scale (w f : V → ℝ) (r : ℝ) :
    avg w (fun x => r * f x) = r * avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem link_flat (w : V → ℝ) (A : V → V → ℝ) (P Q : V → Prop) :
    link w A P Q = avg w fun x => avg w (fun y => bit (P x) * bit (Q y) * A x y) := by
  simp only [link, mul_assoc, avg_scale]

theorem link_rev (w : V → ℝ) (hs : ∀ x y, A x y = A y x) (P Q : V → Prop) :
    link w A P Q = link w A Q P := by
  rw [link_flat, avg_comm, link_flat]
  congr 1
  funext y
  congr 1
  funext x
  rw [hs x y, mul_comm (bit (P x))]

theorem link_add (w : V → ℝ) (A B : V → V → ℝ) (P Q : V → Prop) :
    link w (fun x y => A x y + B x y) P Q = link w A P Q + link w B P Q := by
  simp only [link, mul_add, avg_add]

theorem link_sub (w : V → ℝ) (A B : V → V → ℝ) (P Q : V → Prop) :
    link w (fun x y => A x y - B x y) P Q = link w A P Q - link w B P Q := by
  simp only [link, mul_sub, avg_sub]

theorem link_mono (hw : Prob w) {B : V → V → ℝ}
    (he : ∀ x, P x → ∀ y, Q y → A x y ≤ B x y) :
    link w A P Q ≤ link w B P Q := by
  apply avg_mono hw
  intro x
  by_cases hx : P x
  · refine mul_le_mul_of_nonneg_left (avg_mono hw fun y => ?_) (bit_nonneg _)
    by_cases hy : Q y
    · exact mul_le_mul_of_nonneg_left (he x hx y hy) (bit_nonneg _)
    · rw [bit_false hy, zero_mul, zero_mul]
  · simp [bit_false hx]

theorem link_nonneg (hw : Prob w) (ha : ∀ x y, 0 ≤ A x y) (P Q : V → Prop) :
    0 ≤ link w A P Q :=
  avg_nonneg hw fun x => mul_nonneg (bit_nonneg _)
    (avg_nonneg hw fun y => mul_nonneg (bit_nonneg _) (ha x y))

theorem link_bound (hw : Prob w) (ha : ∀ x y, 0 ≤ A x y)
    {s : ℝ} (he : ∀ x, P x → avg w (A x) ≤ s) (Q : V → Prop) :
    link w A P Q ≤ mass w P * s := by
  rw [mass, ← avg_mul]
  apply avg_mono hw
  intro x
  by_cases hx : P x
  · refine mul_le_mul_of_nonneg_left ((avg_mono hw fun y => ?_).trans (he x hx))
      (bit_nonneg _)
    exact mul_le_of_le_one_left (ha x y) (bit_le _)
  · simp [bit_false hx]

theorem link_cap (hw : Prob w) (ha : ∀ x y, A x y ≤ 1) (P Q : V → Prop) :
    link w A P Q ≤ mass w P * mass w Q := by
  rw [mass, mass, ← avg_mul]
  exact avg_mono hw fun x => mul_le_mul_of_nonneg_left
    (avg_mono hw fun y => mul_le_of_le_one_right (bit_nonneg _) (ha x y)) (bit_nonneg _)

theorem full_link (hw : Prob w) (hn : Near i j)
    (hp : ∀ x, P x → a x = i) (hq : ∀ y, Q y → a y = j) :
    link w (full a) P Q = mass w P * mass w Q := by
  have e : link w (full a) P Q = link w (fun _ _ => 1) P Q := by
    have hall (x : V) (hx : P x) (y : V) (hy : Q y) : full a x y = 1 :=
      bit_true (by rw [hp x hx, hq y hy]; exact hn)
    exact le_antisymm (link_mono hw fun x hx y hy => (hall x hx y hy).le)
      (link_mono hw fun x hx y hy => (hall x hx y hy).ge)
  rw [e]
  simp only [link, mul_one, mass, avg_mul]

theorem link_floor (h : RingModel w A a d) (hn : Near i j)
    (hp : ∀ x, P x → a x = i) (hq : ∀ y, Q y → a y = j) :
    mass w P * (mass w Q - slack (size w a) d i) ≤ link w A P Q := by
  have he := link_bound (A := fun x y => full a x y - A x y) h.prob
    (fun x y => sub_nonneg.mpr (bounded_by_full h x y))
    (s := slack (size w a) d i) (fun x hx => hp x hx ▸ missing_row h x) Q
  rw [link_sub, full_link h.prob hn hp hq] at he
  linarith

theorem link_exact (hw : Prob w) (ha : ∀ x y, A x y ≤ 1)
    (he : link w A P Q = mass w P * mass w Q) {x y : V} (hx : P x) (hy : Q y) :
    A x y = 1 := by
  rw [mass, mass, ← avg_mul] at he
  have hsub (x y : V) : bit (Q y) * A x y ≤ bit (Q y) :=
    mul_le_of_le_one_right (bit_nonneg _) (ha x y)
  have hrow := avg_eq hw (fun k => mul_le_mul_of_nonneg_left
    (avg_mono hw (hsub k)) (bit_nonneg (P k))) he x
  rw [bit_true hx, one_mul, one_mul] at hrow
  have hxy := avg_eq hw (hsub x) hrow y
  rwa [bit_true hy, one_mul] at hxy

end
end OddCut
