import Routes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A finite two-class conditionally independent binary response model.
The input constrains ordinary moments of the joint response pattern law. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

structure Box (ι : Type) where
  a : ι → ℝ
  b : ι → ℝ
  lo : ι → ι → Finset ℝ
  hi : ι → ι → Finset ℝ

structure Regular (B : Box ι) : Prop where
  left : ∀ i, 0 ≤ B.a i
  right : ∀ i, B.b i ≤ 1
  order : ∀ i, B.a i ≤ B.b i
  roomL : ∀ i, B.a i < 1
  roomR : ∀ i, 0 < B.b i
  loSym : ∀ i j, B.lo i j = B.lo j i
  hiSym : ∀ i j, B.hi i j = B.hi j i
  loOff : ∀ i z, z ∈ B.lo i i → False
  hiOff : ∀ i z, z ∈ B.hi i i → False
  loPos : ∀ i j z, z ∈ B.lo i j → 0 < z
  hiPos : ∀ i j z, z ∈ B.hi i j → 0 < z

def Inside (p : ℝ) : Prop := 0 < p ∧ p < 1

structure Rates (ι : Type) where
  r : ι → ℝ
  s : ι → ℝ
  zero : ∀ i, 0 ≤ r i
  one : ∀ i, s i ≤ 1
  oriented : ∀ i, r i < s i

def Rates.gap (q : Rates ι) (i : ι) := q.s i - q.r i

def Rates.avg (q : Rates ι) (p : ℝ) (i : ι) := (1-p)*q.r i + p*q.s i

def bern (p : ℝ) (t : Bool) := if t then p else 1-p

variable [Fintype ι] [DecidableEq ι]

def component (r : ι → ℝ) (y : ι → Bool) := ∏ i, bern (r i) (y i)

def joint (q : Rates ι) (p : ℝ) (y : ι → Bool) :=
  (1-p)*component q.r y + p*component q.s y

def mark (S : Finset ι) (i : ι) (t : Bool) : ℝ :=
  if i ∈ S then (if t then 1 else 0) else 1

def moment (q : Rates ι) (p : ℝ) (S : Finset ι) :=
  ∑ y, joint q p y * ∏ i, mark S i (y i)

def cov (q : Rates ι) (p : ℝ) (i j : ι) :=
  moment q p {i,j} - moment q p {i} * moment q p {j}

def Between (B : Box ι) (x : ι → ι → ℝ) :=
  (∀ i j z, z ∈ B.lo i j → z ≤ x i j) ∧ (∀ i j z, z ∈ B.hi i j → x i j ≤ z)

def Matches (B : Box ι) (p : ℝ) (q : Rates ι) : Prop :=
  (∀ i, B.a i ≤ moment q p {i} ∧ moment q p {i} ≤ B.b i) ∧ Between B (cov q p)

def Realizes (B : Box ι) (p : ℝ) := Inside p ∧ ∃ q, Matches B p q

variable {p : ℝ} {B : Box ι}

omit [DecidableEq ι] in
theorem component_nn {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) (y : ι → Bool) :
    0 ≤ component r y := by
  refine prod_nonneg fun i _ => ?_
  unfold bern; split
  · exact h0 _
  · exact sub_nonneg.mpr (h1 _)

omit [DecidableEq ι] in
theorem joint_nn (q : Rates ι) (hp : Inside p) (y : ι → Bool) : 0 ≤ joint q p y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le)
    (component_nn q.zero (fun i => (q.oriented i).le.trans (q.one i)) y))
    (mul_nonneg hp.1.le (component_nn (fun i => (q.zero i).trans (q.oriented i).le) q.one y))

theorem moment_component (r : ι → ℝ) (S : Finset ι) :
    (∑ y, component r y * ∏ i, mark S i (y i)) = ∏ i ∈ S, r i := by
  have h (i : ι) : (∑ t, bern (r i) t * mark S i t) = if i ∈ S then r i else 1 := by
    rw [show (univ : Finset Bool) = {true,false} by decide]
    by_cases hi : i ∈ S <;> simp [bern, mark, hi]
  unfold component
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => bern (r i) t * mark S i t)]
  simp_rw [h]
  rw [prod_ite_mem,univ_inter]

theorem moment_eq (q : Rates ι) (p : ℝ) (S : Finset ι) :
    moment q p S = (1-p)*(∏ i ∈ S, q.r i) + p*(∏ i ∈ S, q.s i) := by
  simp only [moment,joint,add_mul,mul_assoc,sum_add_distrib]
  rw [← mul_sum,← mul_sum,moment_component,moment_component]

theorem joint_mass (q : Rates ι) (p : ℝ) : ∑ y, joint q p y = 1 := by
  simpa [moment,mark] using moment_eq q p ∅

theorem observed_mean (q : Rates ι) (p : ℝ) (i : ι) : moment q p {i} = q.avg p i := by
  simp [moment_eq,Rates.avg]

theorem observed_cov (q : Rates ι) (p : ℝ) {i j : ι} (h : i ≠ j) :
    cov q p i j = p*(1-p)*q.gap i*q.gap j := by
  simp [cov,moment_eq,Rates.gap,h]
  ring

theorem match_iff (h : Regular B) (p : ℝ) (q : Rates ι) :
    Matches B p q ↔ (∀ i, B.a i ≤ q.avg p i ∧ q.avg p i ≤ B.b i) ∧
    Between B (fun i j => p*(1-p)*q.gap i*q.gap j) := by
  have hl (i j : ι) (z : ℝ) (hz : z ∈ B.lo i j) : i ≠ j := by
    rintro rfl; exact h.loOff _ _ hz
  have hu (i j : ι) (z : ℝ) (hz : z ∈ B.hi i j) : i ≠ j := by
    rintro rfl; exact h.hiOff _ _ hz
  simp only [Matches,observed_mean,Between]
  exact and_congr_right' ⟨fun ⟨l,u⟩ => ⟨fun i j z hz => (l i j z hz).trans_eq
    (observed_cov q p (hl i j z hz)), fun i j z hz => (observed_cov q p (hu i j z hz)).symm.trans_le
    (u i j z hz)⟩,fun ⟨l,u⟩ => ⟨fun i j z hz => (l i j z hz).trans_eq
    (observed_cov q p (hl i j z hz)).symm, fun i j z hz => (observed_cov q p (hu i j z hz)).trans_le
    (u i j z hz)⟩⟩

end Panel
