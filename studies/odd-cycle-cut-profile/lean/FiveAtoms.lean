import BinaryAtoms

/-!
# A five-atom constraint with arbitrary edge capacities

At a vertex of degree d and mass a, the two incident joins together
have capacity ad. Two disjoint joins on the remaining four classes
each require a mass sum at least twice the square root of the distance.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ}
    {a : V → I} {d r : ℝ}

/-- Threshold test for fitting on five atoms. -/
def fits (d r : ℝ) : Prop := 2*r + 4*d*Real.sqrt r ≤ d

theorem incident (h : RingModel w A a d) (hin : Function.Injective a) (x : V) :
    joint w A a (a x) (nx (a x)) + joint w A a (pv (a x)) (a x) =
      size w a (a x) * avg w (A x) := by
  rw [joint_rev w a h.kernel.symm (pv (a x))]
  have hp (y z : V) : bit (cell a (nx (a y)) z) * A y z +
      bit (cell a (pv (a y)) z) * A y z = A y z := by
    by_cases he : 0 < A y z
    · rcases h.shape y z he with he | he
      · simp [cell,bit, he, next_ne_prev]
      · simp [cell,bit, he, (next_ne_prev _).symm]
    · simp [le_antisymm (le_of_not_gt he) (h.kernel.nonneg y z)]
  unfold joint link size mass
  rw [← avg_add,← avg_mul]
  congr 1
  funext y
  by_cases he : a y = a x
  · obtain rfl := hin he
    rw [← mul_add,← avg_add]
    simp_rw [hp]
  · simp [cell,bit_false he]

theorem pair_sqrt (h : RingModel w A a d) (i : I) :
    2 * Real.sqrt (distance w A) ≤ adjacent (size w a) i := by
  have he : distance w A ≤ (adjacent (size w a) i / 2)^2 := by
    unfold adjacent
    linarith [join_cap h i,sq_nonneg (size w a i - size w a (nx i))]
  have hp : 0 ≤ adjacent (size w a) i / 2 := by linarith [adjacent_nonneg h.prob a i]
  linarith [(Real.sqrt_le_iff.mpr ⟨hp,he⟩)]

theorem five_necessary (h : Fixed w A d r) (ht : 3 < 8*d) (hn : Fintype.card V = 5) :
    fits d r := by
  obtain ⟨hf,rfl,x,hx⟩ := h
  obtain ⟨a,ha⟩ := extend hf ht
  have hbi := (Fintype.bijective_iff_surjective_and_card a).mpr
    ⟨ha.onto,hn.trans (Fintype.card_fin _).symm⟩
  have he := incident ha hbi.1 x
  rw [hx] at he
  have cap' (i : I) : distance w A ≤ joint w A a i (nx i) :=
    (distance_le _ _ _).trans_eq (seam_loss ha i)
  have hc := cap' (pv (a x))
  rw [nx_pv] at hc
  have hh : 4 * Real.sqrt (distance w A) ≤ 1 - size w a (a x) := by
    have h1 := pair_sqrt ha (nx (a x))
    have h2 := pair_sqrt ha (pv (pv (a x)))
    have hm := size_total hf.prob a
    rw [around _ (a x)] at hm
    simp only [adjacent,nx_pv] at h1 h2
    linarith
  unfold fits
  linarith [cap' (a x),mul_le_mul_of_nonneg_left hh (show 0 ≤ d by linarith)]

theorem atom_joint (w : I → ℝ) (A : I → I → ℝ) (i j : I) :
    joint w A id i j = w i * (w j * A i j) := by
  simp [joint,link,cell,avg,bit_dec,ite_mul]

theorem atom_bound {w : I → ℝ} {A : I → I → ℝ}
    (h : RingModel w A id d) (hr : ∀ i, r ≤ w i * (w (nx i) * A i (nx i))) :
    r ≤ distance w A := by
  obtain ⟨b,hb⟩ := distance_attained w A
  obtain ⟨i,hi⟩ := odd_conflict b
  rw [← hb,loss_eq h]
  refine le_trans ?_ (single_le_sum (f := arc w A id b) (fun _ _ => arc_nonneg h b _)
    (mem_univ i))
  rw [arc,atom_joint,mono,ite_eq_left hi]
  exact hr _

end
end OddCut
