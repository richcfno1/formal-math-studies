import Realize

noncomputable section
namespace Lump
open Finset

/-! Positive-side cap q, reverse-side cap p with 0 ≤ p ≤ q ≤ 1. -/
def square (p q s t : ℝ) := -p ≤ s ∧ s ≤ q ∧ -p ≤ t ∧ t ≤ q
def rising (p q s t : ℝ) := square p q s t ∧ s ≤ t
def falling (p q s t : ℝ) := square p q s t ∧ t ≤ s

def fullRate (p q : ℝ) := (2+q^2-p*q)/(q*(p+q))
def upRate (p q : ℝ) := 1 + 2*(p+q-2*p*q)/(q^2*(p+q))
def downRate (q : ℝ) := 1 + 2/q^2 + 4/q

theorem triple {x y z a b c d e w : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : |x| ≤ e) (hy : |y| ≤ e) (hz : |z| ≤ e)
    (h : d*w = a*x + b*y + c*z) : |w| ≤ ((a+b+c)/d)*e := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm, ← abs_of_pos hd, ← abs_mul, h]
  calc
    _ ≤ |a*x + b*y| + |c*z| := abs_add_le _ _
    _ ≤ |a*x| + |b*y| + |c*z| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc,
        add_mul, add_mul]
      gcongr

variable {p q : ℝ}

theorem corners (hp : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Can (square p q) (-p) q ∧ Can (square p q) q (-p) ∧ Can (square p q) q q ∧
      Can (rising p q) 0 0 ∧ Can (rising p q) (-p) q ∧ Can (rising p q) q q ∧
      Can (falling p q) 0 0 ∧ Can (falling p q) q 0 ∧ Can (falling p q) q q := by
  simp only [Can, rising, falling, square, abs_le]
  repeat' apply And.intro
  all_goals linarith

theorem full_bound (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Bound (square p q) (fullRate p q) := by
  intro a b c e _ h
  obtain ⟨h1,h2,h3,_⟩ := corners hp hpq hq1
  have hd : 0 < 2*q*(p+q) := by positivity
  have E : fullRate p q = ((1+q)^2 + (1-q)^2 + 2*(1-p*q))/(2*q*(p+q)) := by
    unfold fullRate
    field_simp
    ring
  rw [E]
  apply triple hd (sq_nonneg _) (sq_nonneg _) (by nlinarith) (h _ _ h1) (h _ _ h2)
    (show |-(sample a b c q q)| ≤ e by rw [abs_neg]; exact h _ _ h3)
  unfold sample
  ring

theorem up_bound (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Bound (rising p q) (upRate p q) := by
  intro a b c e _ h
  obtain ⟨_,_,_,h1,h2,h3,_⟩ := corners hp hpq hq1
  have hd : 0 < q^2*(p+q) := by positivity
  have E : upRate p q = ((1-q)^2*(p+q) + 2*q^2 + (p+q-2*p*q))/(q^2*(p+q)) := by
    unfold upRate
    field_simp
    ring
  rw [E]
  apply triple hd (by positivity) (by positivity) (by nlinarith) (h _ _ h1) (h _ _ h2)
    (show |-(sample a b c q q)| ≤ e by rw [abs_neg]; exact h _ _ h3)
  unfold sample
  ring

theorem down_bound (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Bound (falling p q) (downRate q) := by
  intro a b c e _ h
  obtain ⟨_,_,_,_,_,_,h1,h2,h3⟩ := corners hp hpq hq1
  have E : downRate q = ((1+q)^2 + 2*q + 1)/q^2 := by
    unfold downRate
    field_simp
    ring
  rw [E]
  apply triple (sq_pos_of_pos hq) (sq_nonneg _) (by positivity) zero_le_one (h _ _ h1)
    (show |-(sample a b c q 0)| ≤ e by rw [abs_neg]; exact h _ _ h2)
    (show |-(sample a b c q q)| ≤ e by rw [abs_neg]; exact h _ _ h3)
  unfold sample
  ring

end Lump
