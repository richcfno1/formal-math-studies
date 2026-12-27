import Characterization

/-! For arbitrary signs, separate coordinate optima need not coexist.
They do so exactly when their vector passes the same finite tests. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}
variable {a f U : VectorR} {b : ℝ}

def ideal (A : Finset ℕ) (p : VectorR) (R : Finset Line) :=
  truncate (A.card+2) (fun j => ask A p R (basis j))

theorem ideal_attained (hs : Static R) (h : Feasible A p R 0 C) (j : ℕ) :
    Feasible A p R 0 (quote A p R (basis j)) ∧
    quote A p R (basis j) j = ideal A p R j := by
  obtain ⟨hf,he⟩ := exact_price hs h (basis j)
  refine ⟨hf,?_⟩
  unfold ideal truncate
  split
  next hj => rwa [value_basis hj] at he
  next hj => exact hf.valid.ends j (by omega)

theorem ideal_bound (hs : Static R) (h : Feasible A p R 0 C) : C ≤ ideal A p R := by
  intro j
  unfold ideal truncate
  split
  next hj => simpa only [value_basis hj] using price_upper hs h (basis j)
  next hj => exact (h.valid.ends j (by omega)).le

theorem greatest_test (hs : Static R) :
    (∃ C, Top A p R 0 C) ↔ Fits (A.card+2) (book A p R) 0 (ideal A p R) := by
  constructor
  · rintro ⟨C,h⟩
    have he : C = ideal A p R := by
      apply le_antisymm (ideal_bound hs h.1)
      intro j
      obtain ⟨hf,he⟩ := ideal_attained hs h.1 j
      rw [← he]
      exact h.2 _ hf j
    rw [← he]
    exact h.1.book_fits
  · intro h
    obtain ⟨hb,hr⟩ := Fits.union.mp h
    have he (j : ℕ) (hj : A.card+2 ≤ j) : ideal A p R j = 0 :=
      ite_eq_right (not_lt.mpr hj)
    exact ⟨_,⟨realize (valid_of_fits hb he),hr⟩,fun _ hd => ideal_bound hs hd⟩

def interior (n : ℕ) (f : VectorR) (j : ℕ) :=
  if 0 < j ∧ j < n then coef f j else 0

def affine (A : Finset ℕ) (p f : VectorR) :=
  f 0 + slope f 0 * ∑ j ∈ A, p j

theorem realization_price (h : Law A P) (hp : ∀ i ∈ A, margin P i = p i) (f : VectorR) :
    payoff P f = affine A p f + value (A.card+2) (interior A.card f) (calls P) := by
  have hv := h.valid hp
  have he : value (A.card+2) (coef f) (calls P) =
      value (A.card+2) (interior A.card f) (calls P) + slope f 0 * ∑ i ∈ A, p i := by
    rw [value,value,sum_range_succ' _ (A.card+1),sum_range_succ' _ (A.card+1)]
    simp only [coef,interior,lt_self_iff_false,false_and,ite_false,zero_mul,add_zero]
    rw [hv.mean]
    congr 1
    apply sum_congr rfl
    intro j _
    split
    next => rfl
    next hj =>
      rw [hv.ends _ (by omega),mul_zero,mul_zero]
  rw [h.replicate f (show A.card ≤ A.card+2 by omega),he,affine]
  ring

def GoodPayoff (A : Finset ℕ) (p f U : VectorR) (b : ℝ) (C : VectorR) :=
  ∃ P, Law A P ∧ (∀ i ∈ A, margin P i = p i) ∧ calls P = C ∧
    (∀ j < A.card+2, C j ≤ U j) ∧ payoff P f ≤ b

def SafePayoff (A : Finset ℕ) (f : VectorR) :=
  ∀ p U b, (∃ C, GoodPayoff A p f U b C) →
    ∃ D, GoodPayoff A p f U b D ∧ ∀ C, GoodPayoff A p f U b C → C ≤ D

theorem payoff_bound_iff : GoodPayoff A p f U b C ↔
    Bound A p (interior A.card f) U (b-affine A p f) C := by
  constructor
  · rintro ⟨P,h,hp,rfl,hu,hb⟩
    rw [realization_price h hp] at hb
    exact ⟨⟨P,h,hp,rfl⟩,hu,by linarith⟩
  · rintro ⟨⟨P,h,hp,rfl⟩,hu,hb⟩
    exact ⟨P,h,hp,rfl,hu,by rw [realization_price h hp]; linarith⟩

theorem payoff_safe_iff :
    SafePayoff A f ↔ Single (A.card+2) (interior A.card f) := by
  rw [← safe_iff (by simp [interior]) (by simp [interior]) (by simp [interior])]
  simp only [SafePayoff,payoff_bound_iff,Safe]
  refine ⟨?_,fun h p U b => h p U (b-affine A p f)⟩
  intro h p U b
  simpa only [add_sub_cancel_right] using h p U (b+affine A p f)

end Risk
