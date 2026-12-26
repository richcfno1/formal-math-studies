import Assignments
import Replication
import Extremes

/-! Integer rent division with comparison margins, hard price boxes and
a prescribed total. The matrix always uses the assigned-room labelling. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] [Nonempty V] {W : V → V → ℤ}
  {l u : V → ℤ} {T : ℤ}

/-- A computable test for rational feasibility including infeasible matrices. -/
theorem rational_test (hz : ∀ i, W i i = 0) :
    Fractional W l u T ↔
    (∀ i, 0 ≤ close W i i) ∧ liftFloor (close W) l ≤ u ∧
    total (liftFloor (close W) l) ≤ T ∧ T ≤ total (lowerCap (close W) u) := by
  constructor
  · intro h
    obtain ⟨x,_,_,_,_,hx,_⟩ := grid_bracket h
    have hn := close_nonneg hx
    exact ⟨hn,(fractional_iff (close_valid hz hn) _).mp (fractional_close.mp h)⟩
  · rintro ⟨hn,h⟩
    exact fractional_close.mpr ((fractional_iff (close_valid hz hn) _).mpr h)

/-- After endpoint tightening, compute every possible total by the cardinalities
of binary upper sets of the event preorder. -/
theorem integer_test (hz : ∀ i, W i i = 0) :
    Integral W l u T ↔
    (∀ i, 0 ≤ close W i i) ∧ liftFloor (close W) l ≤ u ∧
    ∃ z : Event (liftFloor (close W) l) (lowerCap (close W) u) → ℤ,
      Binary (forces (close W)) z ∧ total z = T - total (liftFloor (close W) l) := by
  constructor
  · rintro ⟨x,hx,⟨hl,hu⟩,ht⟩
    have hn := close_nonneg hx
    have hc := close_valid hz hn
    have hs := (close_iff _).mpr hx
    have hf := (least_above hs hl).trans hu
    exact ⟨hn,hf,(spectrum hc (floor_support hc _) (cap_support hc _)
      (endpoints hc hf) T).mp ⟨x,hs,⟨least_above hs hl,greatest_below hs hu⟩,ht⟩⟩
  · rintro ⟨hn,hf,h⟩
    have hc := close_valid hz hn
    obtain ⟨x,hx,⟨hl,hu⟩,ht⟩ := (spectrum hc (floor_support hc _) (cap_support hc _)
      (endpoints hc hf) T).mpr h
    exact ⟨x,(close_iff _).mp hx,⟨(floor_above hc _).trans hl,hu.trans (cap_below hc _)⟩,ht⟩

/-- Every nonnegative cap box has gap at most K precisely when no class
of globally fixed differences has more than K members. -/
theorem worst_gap (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) (K : ℕ) :
    GapsAtMost W K ↔ Bounded (close W) K :=
  gaps_close.trans (gaps_iff (close_valid hz hn))

variable [DecidableEq V]

/-- The universal no-loss criterion in terms of the reported assignment values.
The premise prevents an unsupported reserve from making the property vacuous. -/
theorem reserve_criterion (v : V → V → ℤ) {r : ℤ} (hr : 0 ≤ r)
    (hn : ∀ i, 0 ≤ close (margin v r) i i) :
    (∀ l u : V → ℤ, 0 ≤ l → ∀ T, Fractional (margin v r) l u T →
      ∃ x, Robust v r x ∧ Inside l u x ∧ total x = T) ↔
    ∀ e : Equiv.Perm V, (∃ i, i ≠ e i) →
      welfare v e + r * moves e < ∑ i, v i i := by
  have hz : ∀ i, margin v r i i = 0 := by intro i; simp [margin]
  have h : Tolerance (margin v r) 0 ↔ Unique (margin v r) := by
    rw [tolerance_iff hz hn, unique_iff hz hn]
  rw [tolerance_zero] at h
  simp only [Integral, Unique, sum_margin] at h
  simp only [robust_iff hr]
  refine h.trans ?_
  apply forall_congr'
  intro e
  exact forall_congr' fun _ => by omega

/-- In the absence of report noise, admissible room caps never impose a
denomination loss exactly when the supported assignment uniquely maximizes welfare. -/
theorem sole_optimum (v : V → V → ℤ) {p : V → ℤ} (hp : Fair v p) :
    (∀ l u : V → ℤ, 0 ≤ l → ∀ T, Fractional (margin v 0) l u T →
      ∃ x, (∃ e, Assigned v e x) ∧ Inside l u x ∧ total x = T) ↔
    ∀ e : Equiv.Perm V, (∃ i, i ≠ e i) → welfare v e < ∑ i, v i i := by
  have hn := close_nonneg ((fair_iff _ _).mp hp)
  have h := reserve_criterion v (by decide : (0:ℤ) ≤ 0) hn
  have hassign (x : V → ℤ) : (∃ e, Assigned v e x) ↔ Fair v x :=
    ⟨fun ⟨_,hg⟩ => transfer hp hg,fun hx => ⟨Equiv.refl _,hx⟩⟩
  simp only [robust_iff le_rfl,zero_mul,add_zero] at h
  simp only [hassign,fair_iff]
  exact h

end Rent
