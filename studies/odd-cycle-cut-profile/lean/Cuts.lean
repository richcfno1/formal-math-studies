import Links

/-! Decompose an arbitrary two-coloring, including those that split classes. -/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}
    {i j : I}

def mono (A : V → V → ℝ) (b : V → Bool) (x y : V) : ℝ :=
  if b x = b y then A x y else 0

/-- Undirected monochromatic edge mass. -/
def loss (w : V → ℝ) (A : V → V → ℝ) (b : V → Bool) : ℝ :=
  avg w (fun x => avg w (mono A b x)) / 2

def joint (w : V → ℝ) (A : V → V → ℝ) (a : V → I) (i j : I) : ℝ :=
  link w A (cell a i) (cell a j)

def arc (w : V → ℝ) (A : V → V → ℝ) (a : V → I) (b : V → Bool) (i : I) : ℝ :=
  joint w (mono A b) a i (nx i)

def piece (a : V → I) (b : V → Bool) (i : I) (t : Bool) (x : V) : Prop :=
  a x = i ∧ b x = t

omit [Fintype V] in
theorem mono_symm (h : Kernel A) (b : V → Bool) (x y : V) :
    mono A b x y = mono A b y x := by simp [mono, h.symm x y, eq_comm (a := b x)]

theorem arc_nonneg (h : RingModel w A a d) (b : V → Bool) (i : I) :
    0 ≤ arc w A a b i := by
  refine link_nonneg h.prob (fun x y => ?_) _ _
  unfold mono
  split
  · exact h.kernel.nonneg _ _
  · exact le_rfl

theorem sum_joint (w : V → ℝ) (A : V → V → ℝ) (a : V → I) :
    ∑ i, ∑ j, joint w A a i j = avg w (fun x => avg w (A x)) := by
  simp only [joint, link_flat, ← avg_sum]
  simp [cell, bit_dec, ite_mul]

theorem joint_rev (w : V → ℝ) (a : V → I) (hs : ∀ x y, A x y = A y x) (i j : I) :
    joint w A a i j = joint w A a j i := link_rev _ hs _ _

theorem joint_of (hw : Prob w) {B : V → V → ℝ}
    (he : ∀ x, a x = i → ∀ y, a y = j → A x y = B x y) :
    joint w A a i j = joint w B a i j :=
  le_antisymm (link_mono hw fun x hx y hy => (he x hx y hy).le)
    (link_mono hw fun x hx y hy => (he x hx y hy).ge)

theorem joint_zero (hw : Prob w) (he : ∀ x, a x = i → ∀ y, a y = j → A x y = 0) :
    joint w A a i j = 0 := by
  rw [joint_of (B := fun _ _ => 0) hw he]
  simp [joint,link,avg]

theorem loss_eq (h : RingModel w A a d) (b : V → Bool) :
    loss w A b = ∑ i, arc w A a b i := by
  have hrow (i : I) : ∑ j, joint w (mono A b) a i j =
      arc w A a b i + arc w A a b (pv i) := by
    have hz (j : I) (hj : ¬Near i j) : joint w (mono A b) a i j = 0 := by
      apply joint_zero h.prob
      intro x hx y hy
      have he : A x y = 0 := le_antisymm (le_of_not_gt fun hp =>
        hj (by rw [← hx, ← hy]; exact h.shape x y hp)) (h.kernel.nonneg x y)
      simp [mono, he]
    have hn : ∀ k, ¬Near k k ∧ ¬Near k (nx (nx k)) ∧ ¬Near k (pv (pv k)) := by decide
    rw [around _ i, hz _ (hn i).1, hz _ (hn i).2.1, hz _ (hn i).2.2]
    simp only [zero_add, add_zero, arc, nx_pv]
    rw [joint_rev w a (mono_symm h.kernel b) i (pv i)]
  rw [loss, ← sum_joint w _ a]
  simp_rw [hrow]
  rw [sum_add_distrib, ← shift_sum (fun i => arc w A a b (pv i))]
  simp only [pv_nx]
  ring

theorem seam_loss (h : RingModel w A a d) (i : I) :
    loss w A (fun x => seam i (a x)) = joint w A a i (nx i) := by
  rw [loss_eq h, sum_eq_single_of_mem i (mem_univ _)]
  · refine joint_of h.prob fun x hx y hy => ?_
    simp [mono, hx, hy, (seam_unique i i).mpr rfl]
  · intro k _ hk
    refine joint_zero h.prob fun x hx y hy => ?_
    simp [mono, hx, hy, seam_unique, hk]

theorem piece_sum (w : V → ℝ) (a : V → I) (b : V → Bool) (i : I) (t : Bool) :
    mass w (piece a b i t) + mass w (piece a b i (!t)) = size w a i := by
  unfold size mass
  rw [← avg_add]
  congr 1
  funext x
  cases t <;> cases hb : b x <;> simp [piece, hb, bit_dec, cell]

theorem joint_pieces (w : V → ℝ) (A : V → V → ℝ) (a : V → I) (b : V → Bool)
    (i j : I) (t : Bool) :
    joint w (mono A b) a i j =
      link w A (piece a b i t) (piece a b j t) +
      link w A (piece a b i (!t)) (piece a b j (!t)) := by
  simp only [joint, link_flat, ← avg_add]
  congr 1
  funext x
  congr 1
  funext y
  cases t <;> cases hx : b x <;> cases hy : b y <;>
    simp [mono, piece, cell, bit_dec, hx, hy]

theorem piece_link (h : RingModel w A a d) (b : V → Bool) (t : Bool) (hn : Near i j) :
    mass w (piece a b i t) * (mass w (piece a b j t) - slack (size w a) d i) ≤
      link w A (piece a b i t) (piece a b j t) :=
  link_floor h hn (fun _ hx => hx.1) (fun _ hy => hy.1)

end
end OddCut
