import PowerPool
import Balance

namespace Slope
open Finset Equiv
variable {α I : Type} [DecidableEq α] [Fintype I] [DecidableEq I]

noncomputable def mass (F : Fam α) := Real.log F.card

theorem box_mass {V : I → Fam α} (ne : ∀ i, (V i).Nonempty) :
    mass (box V) = ∑ i, mass (V i) := by
  simp only [mass, box_size, Nat.cast_prod]
  exact Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (card_pos.mpr (ne i)).ne')

variable [Nonempty I] [Fintype α] [Nonempty α]
set_option maxHeartbeats 380000

/-- Symmetrize all positions before taking powers. The diagonal uses the
actual log size, and each off-diagonal entry pays for its absorbing family. -/
theorem permuted {q : ℝ} (cap : Cap q) (hq : 0 ≤ q) (B : Fam α)
    (V : I → Fam α) (W : I → I → Fam α)
    (ne : ∀ i, (V i).Nonempty) (wn : ∀ i k, (W i k).Nonempty)
    (sub : ∀ i, V i ⊆ B) (extra : ∀ i k, W i k ⊆ B)
    (ic : ∀ i, IC (V i)) (cross : ∀ i k, i ≠ k → Meets (V i) (V k) (W i k))
    (stable : ∀ i k, i ≠ k → Meets (W i k) B (W i k))
    (diag : ∀ i, W i i = V i) (pos : 0 < ∑ i, mass (V i))
    (gap : ∑ i, ∑ k, mass (W i k) < (Fintype.card I : ℝ) * ∑ i, mass (V i)) :
    ∃ x : α, ∑ i, freq (V i) x ≤ q * Fintype.card I := by
  let F := fun i => box (fun σ : Perm I => V (σ i))
  let J := {p : I × I // p.1 ≠ p.2}
  let D := fun j : J => box (fun σ : Perm I => W (σ j.val.1) (σ j.val.2))
  let T := box (fun _ : Perm I => B)
  let f := fun i => mass (V i)
  obtain ⟨o⟩ := ‹Nonempty I›
  have p (i) : (0 : ℝ) < (F i).card :=
    Nat.cast_pos.mpr (card_pos.mpr (box_nonempty (fun σ => ne (σ i))))
  have eq (i) : mass (F i) = score f i := box_mass fun σ => ne (σ i)
  have big : 2 ≤ (F o).card := by
    have g := score_pos f pos o
    rw [← eq, mass, Real.log_pos_iff (p o).le, Nat.one_lt_cast] at g
    exact g
  have sz (i) : (F i).card = (F o).card := by
    have l : mass (F i) = mass (F o) := by rw [eq, eq, score_eq f i o]
    exact_mod_cast Real.log_injOn_pos (p i) (p o) l
  have small (j : J) : (D j).card < (F o).card := by
    have pd : (0 : ℝ) < (D j).card :=
      Nat.cast_pos.mpr (card_pos.mpr (box_nonempty (fun σ => wn (σ j.val.1) (σ j.val.2))))
    have l : mass (D j) < mass (F o) := by
      rw [eq, score_eq f o j.val.1]
      unfold D
      rw [box_mass (fun σ : Perm I => wn (σ j.val.1) (σ j.val.2))]
      exact pair_lt f (fun i k => mass (W i k)) (fun i => by simp [diag, f])
        gap _ _ j.property
    exact_mod_cast (Real.log_lt_log_iff pd (p o)).mp l
  have meet (i k) (h : i ≠ k) : ∃ j, Meets (F i) (F k) (D j) :=
    ⟨⟨(i,k),h⟩, box_meets (P := fun τ : Perm I => V (τ i)) (Q := fun τ => V (τ k))
      (R := fun τ => W (τ i) (τ k)) fun σ : Perm I => cross (σ i) (σ k) (σ.injective.ne h)⟩
  have u := pool (J := J) (α := Perm I × α) cap hq F D T (F o).card big sz small
    (fun i => box_mono (P := fun τ : Perm I => V (τ i)) (Q := fun _ => B) fun τ => sub (τ i))
    (fun j => box_mono (P := fun τ : Perm I => W (τ j.val.1) (τ j.val.2))
      (Q := fun _ => B) fun τ => extra (τ j.val.1) (τ j.val.2))
    (fun i => box_meets (P := fun τ : Perm I => V (τ i)) (Q := fun τ => V (τ i))
      (R := fun τ => V (τ i)) fun τ => ic (τ i)) meet
    (fun j => box_meets (P := fun τ : Perm I => W (τ j.val.1) (τ j.val.2))
      (Q := fun _ => B) (R := fun τ => W (τ j.val.1) (τ j.val.2))
      fun τ => stable (τ j.val.1) (τ j.val.2) (τ.injective.ne j.property))
  obtain ⟨⟨σ,x⟩, hx⟩ := u
  have fe (i) : freq (F i) (σ,x) = freq (V (σ i)) x :=
    box_freq (fun τ : Perm I => V (τ i)) (fun τ => ne (τ i)) σ x
  simp_rw [fe] at hx
  exact ⟨x, (Equiv.sum_comp σ (fun i => freq (V i) x)).symm.le.trans hx⟩

end Slope
