import Envelope
import Quadrature

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

/-- Independent absolute errors in the first 2n moments. -/
def Box (n : ℕ) (m d p : ℕ → ℝ) : Prop :=
  ∀ k, k < 2*n → |m k - p k| ≤ d k

def low (m d : ℕ → ℝ) (k : ℕ) : ℝ := m k + (-1 : ℝ)^k * d k

def high (m d : ℕ → ℝ) (k : ℕ) : ℝ := m k - (-1 : ℝ)^k * d k

def Robust (n : ℕ) (L U : ℝ) (m d : ℕ → ℝ) : Prop :=
  ∀ p, Box n m d p → ∃ x a : Fin n → ℝ, Rule L U p x a

variable {d : ℕ → ℝ}

theorem signed_sq (k : ℕ) : (-1 : ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp

theorem corner_mem (hd : ∀ k, k < 2*n → 0 ≤ d k) (m : ℕ → ℝ) :
    Box n m d (low m d) ∧ Box n m d (high m d) := by
  constructor <;> intro k hk <;> simp [low, high, abs_mul, abs_pow, abs_of_nonneg (hd k hk)]

theorem box_alt : Box n m d p ↔ Alt n (low m d) p ∧ Alt n p (high m d) := by
  have eq (k : ℕ) : |m k - p k| = |(-1 : ℝ)^k * m k - (-1)^k * p k| := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have el (k : ℕ) : (-1 : ℝ)^k * low m d k = (-1)^k * m k + d k := by
    rw [low, mul_add, ← mul_assoc, signed_sq, one_mul]
  have eh (k : ℕ) : (-1 : ℝ)^k * high m d k = (-1)^k * m k - d k := by
    rw [high, mul_sub, ← mul_assoc, signed_sq, one_mul]
  constructor
  · intro hp
    constructor <;> intro k hk <;> have h := hp k hk <;> rw [eq, abs_le] at h
    · rw [el]; linarith
    · rw [eh]; linarith
  · rintro ⟨h, h'⟩ k hk
    specialize h k hk
    specialize h' k hk
    rw [el] at h
    rw [eh] at h'
    rw [eq, abs_le]
    constructor <;> linarith

theorem local_error (hp : Box n m d p) {k : ℕ} (hk : k+1 < 2*n)
    {r : ℝ} (hr : 0 ≤ r) :
    |lower r m k - lower r p k| ≤ d (k+1) + r * d k := by
  rw [show lower r m k - lower r p k = m (k+1) - p (k+1) - r * (m k - p k) by
    unfold lower; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hr]
  exact add_le_add (hp _ hk) (mul_le_mul_of_nonneg_left (hp _ (by omega)) hr)

theorem low_error (m d : ℕ → ℝ) (L : ℝ) (k : ℕ) :
    (-1 : ℝ)^k * (lower L m k - lower L (low m d) k) = d (k+1) + L * d k := by
  unfold lower low
  rw [pow_succ]
  calc
    _ = ((-1 : ℝ)^k * (-1)^k) * (d (k+1) + L * d k) := by ring
    _ = _ := by rw [signed_sq, one_mul]

theorem high_error (m d : ℕ → ℝ) (U : ℝ) (k : ℕ) :
    (-1 : ℝ)^k * (upper U m k - upper U (high m d) k) = d (k+1) + U * d k := by
  unfold upper high
  rw [pow_succ]
  calc
    _ = ((-1 : ℝ)^k * (-1)^k) * (d (k+1) + U * d k) := by ring
    _ = _ := by rw [signed_sq, one_mul]

/-- Two localizing forms suffice. The other two endpoint constraints follow
from the same coefficient comparison as for the interior of the box. -/
theorem robust_test (hn : 0 < n) (hL : 0 ≤ L) (hLU : L < U)
    (hx : Rule L U m x a) (hd : ∀ k, k < 2*n → 0 ≤ d k) :
    Robust n L U m d ↔ PD n (lower L (low m d)) ∧ PD n (upper U (high m d)) := by
  constructor
  · intro h
    obtain ⟨_, _, hl⟩ := h _ (corner_mem hd m).1
    obtain ⟨_, _, hu⟩ := h _ (corner_mem hd m).2
    exact ⟨(rule_pd hl).1, (rule_pd hu).2⟩
  · rintro ⟨hl, hu⟩ p hp
    have hpos (i : Fin n) := hL.trans (hx.left i).le
    refine quadrature hn hLU ?_ ?_
    · apply pd_envelope (lower_gram hx) hx.mono.injective hpos hl
      intro i j
      rw [low_error]
      exact local_error hp (by omega) hL
    · apply pd_envelope (upper_gram hx) hx.mono.injective hpos hu
      intro i j
      rw [high_error, show upper U m (i.val + j.val) - upper U p (i.val + j.val) =
          -(lower U m (i.val + j.val) - lower U p (i.val + j.val)) by
            unfold upper lower; ring, abs_neg]
      exact local_error hp (by omega) (hL.trans hLU.le)

theorem segment_mem (hd : ∀ k, k < 2*n → 0 ≤ d k) (m : ℕ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Box n m d (fun k => (1-t)*low m d k + t*high m d k) := by
  obtain ⟨hl, hu⟩ := corner_mem hd m
  intro k hk
  rw [show m k - ((1-t)*low m d k + t*high m d k) =
    (1-t)*(m k-low m d k) + t*(m k-high m d k) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hl k hk) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hu k hk) ht.1)).trans_eq (by ring)

/-- No feasibility assumption on the center is needed when the two entire
corner rules are given. -/
theorem two_corners (hn : 0 < n) (hL : 0 ≤ L) (hLU : L < U)
    (hd : ∀ k, k < 2*n → 0 ≤ d k) :
    Robust n L U m d ↔
      (∃ x a : Fin n → ℝ, Rule L U (low m d) x a) ∧
      (∃ y b : Fin n → ℝ, Rule L U (high m d) y b) := by
  constructor
  · exact fun h => ⟨h _ (corner_mem hd m).1, h _ (corner_mem hd m).2⟩
  rintro ⟨⟨x, a, hl⟩, ⟨y, b, hu⟩⟩
  have mid (r s : ℕ → ℝ) (h : PD n r) (h' : PD n s) (f : ℕ → ℝ)
      (he : ∀ k, 2 * f k = r k + s k) : PD n f := by
    intro v hv
    have hh : 2 * form f v = form r v + form s v := by
      simp only [form, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, he, mul_add]
    linarith only [hh, h v hv, h' v hv]
  obtain ⟨u, c, hc⟩ := quadrature (m := m) hn hLU
    (mid _ _ (rule_pd hl).1 (rule_pd hu).1 _ (by intro k; unfold lower low high; ring))
    (mid _ _ (rule_pd hl).2 (rule_pd hu).2 _ (by intro k; unfold upper low high; ring))
  exact (robust_test hn hL hLU hc hd).mpr ⟨(rule_pd hl).1, (rule_pd hu).2⟩

end Prony
