import Separation

/-! A price paid in q subunits of a cent is represented by its numerator.
All quota operations use Euclidean division, including for negative amounts. -/
namespace Rent
open Finset

variable {V : Type} {W : V → V → ℤ} {q : ℤ} {p l u : V → ℤ}

def scale (q : ℤ) (x : V → ℤ) (i : V) := q * x i

def onGrid (W : V → V → ℤ) (q : ℤ) (p : V → ℤ) :=
  ∀ i j, p i - p j ≤ q * W i j

def down (p : V → ℤ) (q : ℤ) (i : V) := p i / q

def up (p : V → ℤ) (q : ℤ) (i : V) := -((-p i) / q)

theorem divide_edge {a b c : ℤ} (hq : 0 < q) (h : a - b ≤ q * c) :
    a / q - b / q ≤ c := by
  rw [sub_le_iff_le_add, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hq]
  have hb := (Int.ediv_lt_iff_lt_mul hq).mp (show b / q < b / q + 1 by omega)
  linarith

theorem down_support (hq : 0 < q) (hp : onGrid W q p) : Supports W (down p q) :=
  fun i j => divide_edge hq (hp i j)

theorem up_support (hq : 0 < q) (hp : onGrid W q p) : Supports W (up p q) := by
  intro i j
  have h : -p j - -p i ≤ q * W i j := by have := hp i j; omega
  have := divide_edge hq h
  unfold up
  omega

theorem down_le (hq : 0 < q) (p : V → ℤ) (i : V) :
    q * down p q i ≤ p i := by
  rw [mul_comm]
  exact (Int.le_ediv_iff_mul_le hq).mp le_rfl

theorem le_up (hq : 0 < q) (p : V → ℤ) (i : V) :
    p i ≤ q * up p q i := by
  have hh := (Int.le_ediv_iff_mul_le hq).mp (le_refl (-p i / q))
  unfold up
  linarith

theorem down_up (hq : 0 < q) (p : V → ℤ) : down p q ≤ up p q :=
  fun i => le_of_mul_le_mul_left ((down_le hq p i).trans (le_up hq p i)) hq

theorem down_lower (hq : 0 < q) (h : scale q l ≤ p) : l ≤ down p q := by
  intro i
  apply (Int.le_ediv_iff_mul_le hq).mpr
  rw [mul_comm]
  exact h i

theorem up_upper (hq : 0 < q) (h : p ≤ scale q u) : up p q ≤ u := by
  intro i
  change -((-p i) / q) ≤ u i
  rw [neg_le, Int.le_ediv_iff_mul_le hq, neg_mul, neg_le_neg_iff, mul_comm]
  exact h i

variable [Fintype V]

theorem down_up_total (hq : 0 < q) {T : ℤ} (ht : total p = q * T) :
    total (down p q) ≤ T ∧ T ≤ total (up p q) := by
  constructor
  · apply le_of_mul_le_mul_left _ hq
    rw [← ht, total, mul_sum]
    exact sum_le_sum fun i _ => down_le hq p i
  · apply le_of_mul_le_mul_left _ hq
    rw [← ht, total, total, mul_sum]
    exact sum_le_sum fun i _ => le_up hq p i

/-- Feasibility on some rational grid with an integral prescribed total. -/
def Fractional (W : V → V → ℤ) (l u : V → ℤ) (T : ℤ) : Prop :=
  ∃ q p, 0 < q ∧ onGrid W q p ∧ Inside (scale q l) (scale q u) p ∧ total p = q * T

theorem grid_bracket {T : ℤ} (h : Fractional W l u T) :
    ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ u ∧ Supports W a ∧ Supports W b ∧
      total a ≤ T ∧ T ≤ total b := by
  obtain ⟨q,p,hq,hp,hi,ht⟩ := h
  exact ⟨_,_,down_lower hq hi.1,down_up hq p,up_upper hq hi.2,down_support hq hp,
    up_support hq hp,down_up_total hq ht⟩

theorem interpolate {x y : V → ℤ} (hx : Supports W x) (hy : Supports W y)
    (hxy : x ≤ y) (hl : l ≤ x) (hu : y ≤ u) {T : ℤ} (ha : total x ≤ T) (hb : T ≤ total y) :
    Fractional W l u T := by
  rcases ha.eq_or_lt with he | ht
  · exact ⟨1,x,by decide,fun i j => by simpa using hx i j,
      by simpa [show ∀ a : V → ℤ, scale 1 a = a from fun a => funext fun i => one_mul _,Inside] using (show l ≤ x ∧ x ≤ u from ⟨hl,hxy.trans hu⟩),
      by simpa using he⟩
  let a := total y - T
  let b := T - total x
  have h₁ : 0 ≤ a := sub_nonneg.mpr hb
  have h₂ : 0 < b := sub_pos.mpr ht
  let p := fun i => a * x i + b * y i
  refine ⟨a+b,p,by omega,?_,⟨?_,?_⟩,?_⟩
  · intro i j
    unfold p
    linarith only [mul_le_mul_of_nonneg_left (hx i j) h₁, mul_le_mul_of_nonneg_left (hy i j) h₂.le]
  · intro i
    change (a+b) * l i ≤ a * x i + b * y i
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl i) h₁)
      (mul_le_mul_of_nonneg_left ((hl.trans hxy) i) h₂.le)
  · intro i
    change a * x i + b * y i ≤ (a+b) * u i
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hxy.trans hu) i) h₁)
      (mul_le_mul_of_nonneg_left (hu i) h₂.le)
  · change (∑ i, (a*x i + b*y i)) = _
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    change a * total x + b * total y = _
    unfold a b
    ring

theorem fractional_iff [Nonempty V] (hc : Closed W) (T : ℤ) :
    Fractional W l u T ↔ liftFloor W l ≤ u ∧ total (liftFloor W l) ≤ T ∧
      T ≤ total (lowerCap W u) := by
  constructor
  · intro h
    obtain ⟨a,b,hl,hab,hu,ha,hb,ht,ht'⟩ := grid_bracket h
    have hfa := least_above ha hl
    exact ⟨hfa.trans (hab.trans hu),(total_mono hfa).trans ht,
      ht'.trans (total_mono (greatest_below hb hu))⟩
  · rintro ⟨h,hl,hu⟩
    exact interpolate (floor_support hc _) (cap_support hc _) (endpoints hc h)
      (floor_above hc _) (cap_below hc _) hl hu

end Rent
