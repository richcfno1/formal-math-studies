import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A rank bound for simultaneous wires over the integers -/

namespace Wire

/-- A single fibre factors through either its edge set or the second input index. -/
theorem split_fibre {S U V W : Type} [Fintype S] [Fintype V] [DecidableEq V]
    (A : U → ℤ) (B : S → V → ℤ) (C : S → W → ℤ) :
    ∃ (P : U × V → Fin (min (Fintype.card V) (Fintype.card S)) → ℤ)
      (Q : Fin (min (Fintype.card V) (Fintype.card S)) → W → ℤ),
      ∀ (u : U) (v : V) (t : W),
        (∑ k, P (u,v) k * Q k t) = ∑ e : S, A u * B e v * C e t := by
  rcases le_total (Fintype.card V) (Fintype.card S) with h | h
  · rw [min_eq_left h]
    let f := (Fintype.equivFin V).symm
    refine ⟨fun x k => if x.2 = f k then A x.1 else 0,
      fun k t => ∑ e, B e (f k) * C e t, ?_⟩
    intro u v t
    have he := f.sum_comp (fun w => (if v = w then A u else 0) * ∑ e, B e w * C e t)
    refine he.trans ?_
    simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]
    simp only [Finset.mul_sum,mul_assoc]
  · rw [min_eq_right h]
    let f := (Fintype.equivFin S).symm
    refine ⟨fun x k => A x.1 * B (f k) x.2,fun k => C (f k),?_⟩
    intro u v t
    exact f.sum_comp (fun e => A u * B e v * C e t)

variable {I J U V E : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V] [DecidableEq E]

omit [Fintype J] [DecidableEq J] [DecidableEq E] in
/-- The identity on pairs factors through the disjoint union of the smaller
of the two local index sets at every left vertex. -/
theorem wire_bound (a : E → I) (b : E → J) (A : I → U → ℤ)
    (B : J → V → ℤ) (C : E → U × V → ℤ)
    (h : ∀ (u : U) (v : V) (t : U × V),
      (∑ e : E, A (a e) u * B (b e) v * C e t) = if (u,v) = t then 1 else 0) :
    Fintype.card U * Fintype.card V ≤
      ∑ i : I, min (Fintype.card V) (Fintype.card {e : E // a e = i}) := by
  let n := fun i => min (Fintype.card V) (Fintype.card {e : E // a e = i})
  have local_factor (i : I) :=
    split_fibre (A i) (fun e : {e : E // a e = i} => B (b e)) (fun e => C e)
  choose P Q hPQ using local_factor
  let W := Σ i : I, Fin (n i)
  let X : Matrix (U × V) W ℤ := Matrix.of (fun x k => P k.1 x k.2)
  let Y : Matrix W (U × V) ℤ := Matrix.of (fun k t => Q k.1 k.2 t)
  have hXY : X * Y = 1 := by
    apply Matrix.ext
    rintro ⟨u,v⟩ t
    rw [Matrix.mul_apply,Matrix.one_apply,← h]
    rw [Fintype.sum_sigma, ← Fintype.sum_fiberwise a]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (hPQ i u v t).trans ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [e.property]
  calc
    _ = (1 : Matrix (U × V) (U × V) ℤ).rank := by rw [Matrix.rank_one,Fintype.card_prod]
    _ = (X * Y).rank := by rw [hXY]
    _ ≤ X.rank := Matrix.rank_mul_le_left X Y
    _ ≤ Fintype.card W := Matrix.rank_le_card_width X
    _ = _ := by simp only [W, Fintype.card_sigma, Fintype.card_fin, n]

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
/-- The corresponding bound at the right vertices, by swapping the two inputs. -/
theorem wire_bound_right (a : E → I) (b : E → J) (A : I → U → ℤ)
    (B : J → V → ℤ) (C : E → U × V → ℤ)
    (h : ∀ (u : U) (v : V) (t : U × V),
      (∑ e : E, A (a e) u * B (b e) v * C e t) = if (u,v) = t then 1 else 0) :
    Fintype.card U * Fintype.card V ≤
      ∑ j : J, min (Fintype.card U) (Fintype.card {e : E // b e = j}) := by
  rw [Nat.mul_comm]
  apply wire_bound b a B A (fun e t => C e t.swap)
  intro v u t
  have he : ((u,v) = t.swap) ↔ ((v,u) = t) :=
    (Prod.swap_eq_iff_eq_swap (x := (u,v)) (y := t)).symm
  have ht := h u v t.swap
  simp only [he] at ht
  refine Eq.trans ?_ ht
  exact Finset.sum_congr rfl fun e _ => by rw [mul_comm (B (b e) v) (A (a e) u)]

end Wire
