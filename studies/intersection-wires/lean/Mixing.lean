import Limit

/-! # A left input must mix basis vectors in every six by seven solution

This statement concerns edge coordinates. The change from the original table
to those coordinates already involves an integer linear combination.
-/

namespace Wire

variable {E I J : Type} [Fintype E] {p q : ℕ}

/-- A fixed target row needs at least q contributing edges. -/
theorem active (r : E → I) (s : E → J)
    (A : I → Fin p → ℤ) (B : J → Fin q → ℤ) (C : E → Fin p × Fin q → ℤ)
    (h : ∀ u v t, (∑ e, A (r e) u * B (s e) v * C e t) =
      if (u,v) = t then 1 else 0) (u : Fin p) :
    q ≤ ∑ e : E, if A (r e) u ≠ 0 then 1 else 0 := by
  let S := {e : E // A (r e) u ≠ 0}
  let X : Matrix (Fin q) S ℤ := Matrix.of fun v e => A (r e) u * B (s e) v
  let Y : Matrix S (Fin q) ℤ := Matrix.of fun e w => C e (u,w)
  have hXY : X * Y = 1 := by
    apply Matrix.ext
    intro v w
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h₁ := h u v (u,w)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e => A (r e) u ≠ 0)] at h₁
    have hz : (∑ e : {e : E // ¬ A (r e) u ≠ 0},
        A (r e) u * B (s e) v * C e (u,w)) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have h₀ : A (r e) u = 0 := not_not.mp e.property
      simp [h₀]
    rw [hz,add_zero] at h₁
    simp only [Prod.mk.injEq, true_and, eq_self] at h₁
    exact h₁
  have hle := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  rw [hXY, Matrix.rank_one, Fintype.card_fin] at hle
  simpa only [S, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id] using hle

/-- Any integer prices with 6 times price covering degree force each of the
seven-column target rows to use at least two units of price. -/
theorem row_price [Fintype I] [DecidableEq I] (r : E → I) (s : E → J)
    (A : I → Fin p → ℤ) (B : J → Fin q → ℤ) (C : E → Fin p × Fin q → ℤ)
    (h : ∀ u v t, (∑ e, A (r e) u * B (s e) v * C e t) =
      if (u,v) = t then 1 else 0) (u : Fin p) (c : I → ℕ)
    (hc : ∀ i, Fintype.card {e : E // r e = i} ≤ 6 * c i) (hq : 6 < q) :
    2 ≤ ∑ i, if A i u ≠ 0 then c i else 0 := by
  have hle : q ≤ 6 * (∑ i, if A i u ≠ 0 then c i else 0) := by
    apply (active r s A B C h u).trans
    rw [← Fintype.sum_fiberwise r, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he (x : {e : E // r e = i}) : r x = i := x.property
    simp only [he, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, mul_zero]
    split
    · exact hc i
    · simp
  omega

def price (i : Fin 3 × Fin 3) : ℕ := if i = (2,2) then 2 else 1

def NoMix (A : I → Fin p → ℤ) : Prop :=
  ∀ i u v, A i u ≠ 0 → A i v ≠ 0 → u = v

theorem mixing_required (A : Fin 3 × Fin 3 → Fin 6 → ℤ)
    (B : Fin 3 × Fin 3 → Fin 7 → ℤ) (C : Fin 7 × Fin 7 → Fin 6 × Fin 7 → ℤ)
    (h : ∀ u v t, eval (square edges) (fun i => A i u) (fun j => B j v)
      (fun e => C e t) = if (u,v) = t then 1 else 0) : ¬ NoMix A := by
  intro hm
  have hc : ∀ i, Fintype.card {e // (square edges).first e = i} ≤ 6 * price i := by
    decide +kernel
  have h₁ (u : Fin 6) := row_price (square edges).first (square edges).second
    A B C h u price hc (by decide)
  have h₂ (i : Fin 3 × Fin 3) :
      (∑ u, if A i u ≠ 0 then price i else 0) ≤ price i := by
    by_cases hx : ∃ u, A i u ≠ 0
    · obtain ⟨u,hu⟩ := hx
      rw [Finset.sum_eq_single u]
      · simp [hu]
      · intro v _ hv
        have hz : A i v = 0 := by by_contra hn; exact hv (hm i v u hn hu)
        simp [hz]
      · simp
    · push Not at hx
      simp [hx]
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun u _ => h₁ u
  rw [Finset.sum_comm (γ := Fin 6) (α := Fin 3 × Fin 3)] at hlo
  have hall := hlo.trans (Finset.sum_le_sum fun i _ => h₂ i)
  exact (by decide +kernel : ¬ ((∑ _ : Fin 6, 2 : ℕ) ≤ ∑ i, price i)) hall

end Wire
