import Interior
import Mathlib.Analysis.Real.Sqrt

/-!
# The attainable region at fixed minimum degree

The two axes use vertex masses summing to one. Requiring the minimum
degree to be attained changes the region at its upper edge.
-/

namespace OddCut

open Finset

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d r : ℝ}

def Fixed (w : V → ℝ) (A : V → V → ℝ) (d r : ℝ) : Prop :=
  Dense w A d ∧ distance w A = r ∧ ∃ x, avg w (A x) = d

def Region (d r : ℝ) : Prop :=
  5*d ≤ 2 ∧ (3*d-1)^2 ≤ r ∧ r ≤ 1/25 ∧ (r = 1/25 → d = 2/5)

theorem necessary (h : Fixed w A d r) (ht : 3 < 8*d) : Region d r := by
  obtain ⟨hd,rfl,x,hx⟩ := h
  obtain ⟨hu,hl,hh⟩ := distance_bounds hd ht
  refine ⟨hu,hl,hh,fun he => ?_⟩
  obtain ⟨a,ha⟩ := extend hd ht
  obtain ⟨hA,hm⟩ := (distance_max ha ht.le).mp he
  rw [hA,full_row,hm] at hx
  unfold balanced at hx
  linarith

theorem realize (ht : 3 < 8*d) (hr : Region d r) :
    ∃ n : ℕ, (n = 5 ∨ n = 7) ∧ ∃ (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
      Binary A ∧ Fixed w A d r := by
  obtain ⟨hd,hl,hu,he⟩ := hr
  have hp : 0 < low d := by unfold low; linarith
  rcases hl.eq_or_lt with h | h
  · obtain ⟨hf,hb,h0⟩ := bottom_example hp hd
    exact ⟨5,Or.inl rfl,_,_,full_binary id,hf,hb.trans h,0,h0⟩
  · have htop : r < 1/25 := by
      apply hu.lt_of_ne
      intro hz
      rw [he hz,hz] at h
      norm_num at h
    have hr0 : 0 < r := (sq_pos_of_pos hp).trans h
    have hq := Real.sq_sqrt hr0.le
    have hq0 := Real.sqrt_pos_of_pos hr0
    have hleft : low d < Real.sqrt r := by
      change low d ^ 2 < r at h
      nlinarith
    have hright : 5 * Real.sqrt r < 1 := by nlinarith
    obtain ⟨w,hf,hw,h7⟩ := interior_example (by linarith : 1/3 < d) hleft hq0 hright
    exact ⟨7,Or.inr rfl,w,edge7,edge7_binary,hf,hw.trans hq,6,h7⟩

/-- Even with arbitrary edge capacities and arbitrarily many atoms, every
feasible point has a binary realization on five or seven atoms. -/
theorem spectrum (ht : 3 < 8*d) :
    (∃ (n : ℕ) (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ), Fixed w A d r) ↔ Region d r := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact necessary h ht
  · intro hr
    obtain ⟨n,_,w,A,_,h⟩ := realize ht hr
    exact ⟨n,w,A,h⟩

theorem lower_degree_spectrum (ht : 3 < 8*d) :
    (∃ (n : ℕ) (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
      Dense w A d ∧ distance w A = r) ↔ 5*d ≤ 2 ∧ (3*d-1)^2 ≤ r ∧ r ≤ 1/25 := by
  constructor
  · rintro ⟨_,_,_,h,rfl⟩
    exact distance_bounds h ht
  · rintro ⟨hd,hl,hu⟩
    by_cases he : r = 1/25
    · obtain ⟨hf,hb,_⟩ := bottom_example (d := 2/5) (by norm_num [low]) (by norm_num)
      have he' : low (2/5)^2 = r := by rw [he];norm_num [low]
      exact ⟨5,_,_,⟨hf.prob,hf.kernel,hf.free,hf.odd,fun x =>
        le_trans (by linarith) (hf.degree x)⟩,hb.trans he'⟩
    obtain ⟨n,w,A,h,heq,_⟩ := (spectrum ht).mpr ⟨hd,hl,hu,fun e => (he e).elim⟩
    exact ⟨n,w,A,h,heq⟩

end OddCut
