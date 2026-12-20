import Test

noncomputable section
namespace Dispersion
open Finset


/-- Completed row and column lengths in an i by j rectangle. -/
structure Rect (d e : Seq) (i j : ℕ) : Prop where
  left : ∀ x < i, d x ≤ j
  right : ∀ y < j, e y ≤ i
  cells : ∀ x < i, ∀ y < j, y < d x ↔ e y ≤ x
  cut : ∀ x < i, ∀ y < j, d x * e y < (x+1)*(y+1)
  side : ∀ x < i, d x * i < (x+1)*(j+1)
  top : ∀ y < j, e y * j < (y+1)*(i+1)
  total : area d i + area e j = i*j

variable {d e : Seq} {x y i j : ℕ}

theorem area_succ (d : Seq) (i : ℕ) : area d (i+1) = area d i + d i := sum_range_succ _ _

theorem origin (d e : Seq) : Rect d e 0 0 := by
  constructor <;> simp [area]

theorem Rect.flip (h : Rect d e i j) : Rect e d j i := by
  refine ⟨h.right,h.left,?_,?_,h.top,h.side,by rw [add_comm,h.total,mul_comm]⟩
  · intro y hy x hx
    have := h.cells x hx y hy
    omega
  intro y hy x hx
  rw [mul_comm,mul_comm (y+1)]
  exact h.cut x hx y hy

theorem Rect.lower (h : Rect d e i j) (hx : x < i)
    (a : (x+1)*(j+1) ≤ (i+1)*d x) (k : ℕ) (hk : k < i) :
    (k+1)*(j+1) < (i+1)*(d k+1) := by
  by_cases v : d k < j
  · have b := h.cells k hk (d k) v
    have c := h.cut x hx (d k) v
    have u : d x * (k+1) < (x+1)*(d k+1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) c
    apply lt_of_mul_lt_mul_left' (a := x+1)
    nlinarith [Nat.mul_le_mul_left (k+1) a,Nat.mul_lt_mul_of_pos_left u
      (Nat.zero_lt_succ i)]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hk)
    (Nat.zero_lt_succ j)) (Nat.mul_le_mul_left _ (by omega))

theorem Rect.lean_left (h : Rect d e i j) (w : area d i ≤ area e j) (x : ℕ) (hx : x < i) :
    (i+1)*d x < (x+1)*(j+1) := by
  by_contra! a
  have g := h.lower hx a
  have m (k : ℕ) (hk : k < i) :
      j ≤ d k + d (i-1-k) ∧ (k=x → j < d k + d (i-1-k)) := by
    have u := g k hk
    have v := g (i-1-k) (by omega)
    have t : (k+1)*(j+1) + (i-1-k+1)*(j+1) = (i+1)*(j+1) := by
      rw [← add_mul,show k+1+(i-1-k+1)=i+1 by omega]
    constructor
    · have : (i+1)*(j+1) < (i+1)*(d k+d (i-1-k)+2) := by nlinarith
      have := lt_of_mul_lt_mul_left' this
      omega
    rintro rfl
    apply lt_of_mul_lt_mul_left' (a := i+1)
    nlinarith
  have z := sum_lt_sum (s := range i) (fun k hk => (m k (mem_range.mp hk)).1)
    ⟨x,mem_range.mpr hx,(m x hx).2 rfl⟩
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_range_reflect d,← area] at z
  have := h.total
  omega

theorem Rect.extend (h : Rect d e i j) (w : area d i ≤ area e j) (a : d i = j) :
    Rect d e (i+1) j := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain rfl|b := eq_or_lt_of_le (Nat.le_of_lt_succ hx)
    · exact a.le
    exact h.left _ b
  · intro y hy
    exact Nat.le_succ_of_le (h.right _ hy)
  · intro x hx y hy
    obtain rfl|b := eq_or_lt_of_le (Nat.le_of_lt_succ hx)
    · have := h.right _ hy; omega
    exact h.cells x b y hy
  · intro x hx y hy
    obtain rfl|b := eq_or_lt_of_le (Nat.le_of_lt_succ hx)
    · rw [a]
      rw [mul_comm j,mul_comm _ (y+1)]
      exact h.top y hy
    exact h.cut x b y hy
  · intro x hx
    obtain rfl|b := eq_or_lt_of_le (Nat.le_of_lt_succ hx)
    · rw [a,mul_comm j]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
    rw [mul_comm]
    exact h.lean_left w x b
  · intro y hy
    exact (h.top y hy).trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _))
  rw [area_succ,a,add_right_comm,h.total,Nat.succ_mul]

end Dispersion
