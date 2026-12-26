import CylOrder

/-!
# A periodic lift of the marked sites

A period contains k marked and h unmarked sites. Fix a mark as origin.
The i-th mark has coordinate i + p(i), so p(i) counts unmarked sites
before it. Its nondecreasing increments may be zero.
-/

namespace Cylinder
open Finset

structure Profile (k h : ℕ) where
  p : ℕ → ℕ
  origin : p 0 = 0
  mono : Monotone p
  period : ∀ i, p (i+k) = p i + h

variable {k h r i : ℕ} (A : Profile k h)

def gaps (i r : ℕ) := A.p (i+r) - A.p i
def arc (i r : ℕ) := r + gaps A i r

def Packed : Prop := ∀ r < k, ∀ i < k, gaps A i r = 0 ∨ gaps A i r = h

def Balanced : Prop :=
  ∀ r < k, ∀ i < k, ∀ j < k, gaps A i r ≤ gaps A j r + 1

def clump (hk : 0 < k) (h : ℕ) : Profile k h where
  p i := i / k * h
  origin := by simp
  mono _ _ e := Nat.mul_le_mul_right _ (Nat.div_le_div_right e)
  period i := by rw [Nat.add_div_right _ hk, add_mul, one_mul]

def regular (hk : 0 < k) (h : ℕ) : Profile k h where
  p i := i * h / k
  origin := by simp
  mono _ _ e := Nat.div_le_div_right (Nat.mul_le_mul_right _ e)
  period i := by rw [add_mul, Nat.add_mul_div_left _ _ hk]

theorem clump_packed (hk : 0 < k) (h : ℕ) : Packed (clump hk h) := by
  intro r hr i hi
  have he : (i+r) / k < 2 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  simp only [gaps, clump, Nat.div_eq_of_lt hi, zero_mul, Nat.sub_zero]
  have := Nat.zero_le ((i+r)/k)
  rcases (show (i+r)/k = 0 ∨ (i+r)/k = 1 by omega) with h | h <;> simp [h]

theorem regular_bounds (hk : 0 < k) (h i r : ℕ) :
    r*h/k ≤ gaps (regular hk h) i r ∧ gaps (regular hk h) i r ≤ r*h/k+1 := by
  have hu (x : ℕ) : x < x/k*k+k := by
    have hm := Nat.div_add_mod x k
    rw [mul_comm k] at hm
    have := Nat.mod_lt x hk
    omega
  have hl : i*h/k + r*h/k ≤ (i+r)*h/k := by
    refine (Nat.le_div_iff_mul_le hk).mpr ?_
    rw [add_mul, add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hh : (i+r)*h/k < i*h/k + r*h/k + 2 := by
    refine (Nat.div_lt_iff_lt_mul hk).mpr ?_
    rw [add_mul, add_mul, add_mul]
    have hi := hu (i*h)
    have hr := hu (r*h)
    omega
  have := Nat.zero_le (r*h/k)
  simp only [gaps, regular]
  omega

theorem regular_balanced (hk : 0 < k) (h : ℕ) : Balanced (regular hk h) := by
  intro r _ i _ j _
  exact (regular_bounds hk h i r).2.trans (Nat.succ_le_succ (regular_bounds hk h j r).1)

theorem gap_add (i r : ℕ) : gaps A i r + A.p i = A.p (i+r) :=
  Nat.sub_add_cancel (A.mono (Nat.le_add_right _ _))

theorem gap_limit (i : ℕ) (hr : r ≤ k) : gaps A i r ≤ h := by
  have := A.mono (Nat.add_le_add_left hr i)
  rw [A.period] at this
  unfold gaps
  omega

theorem gap_join (i r s : ℕ) : gaps A i (r+s) = gaps A i r + gaps A (i+r) s := by
  have ha := gap_add A i (r+s)
  have hb := gap_add A i r
  have hc := gap_add A (i+r) s
  rw [add_assoc] at hc
  omega

theorem gap_period (i r : ℕ) : gaps A (i+k) r = gaps A i r := by
  unfold gaps
  rw [Nat.add_right_comm i k r, A.period, A.period]
  omega

theorem arc_strict (i : ℕ) : StrictMono (arc A i) := by
  intro r s hrs
  exact Nat.add_lt_add_of_lt_of_le hrs
    (Nat.sub_le_sub_right (A.mono (Nat.add_le_add_left hrs.le _)) _)

theorem arc_bound (i : ℕ) (hr : r < k) : arc A i r < k+h :=
  Nat.add_lt_add_of_lt_of_le hr (gap_limit A i hr.le)

theorem gap_sum (r : ℕ) : ∑ i ∈ range k, gaps A i r = r*h := by
  have he := sum_range_add A.p r k
  rw [add_comm r k, sum_range_add] at he
  simp only [add_comm k, add_comm r, A.period, sum_add_distrib, sum_const, card_range, smul_eq_mul] at he
  have hg : ∑ i ∈ range k, A.p (i+r) = (∑ i ∈ range k, gaps A i r) + ∑ i ∈ range k, A.p i := by
    simp only [← sum_add_distrib, gap_add]
  omega

end Cylinder
