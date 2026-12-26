import MomentDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
The signed difference of two moment vectors is nonnegative on products of
linear factors `r - t` with positive roots. A zero of this functional forces
equality at all the covered degrees. A mixed set of double roots then lets us
compare each pair of nodes without an assumption about interlacing.
-/

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- The difference of two quadratures on the function `f(t) (-t)^k`. -/
def contrast (x a y b : Fin n → ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (∑ i, a i * f (x i) * (-x i)^k) - ∑ i, b i * f (y i) * (-y i)^k

/-- Equality of a nonnegative test forces agreement in degrees `k` through `k+d`. -/
def Covers (m p : ℕ → ℝ) (k d : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ (q = 0 → ∀ j, k ≤ j → j ≤ k + d → m j = p j)

lemma covers_step {k d : ℕ} {q r z : ℝ} (hz : 0 < z)
    (hq : Covers m p k d q) (hr : Covers m p (k + 1) d r) :
    Covers m p k (d + 1) (z * q + r) := by
  have hp := mul_nonneg hz.le hq.1
  refine ⟨add_nonneg hp hr.1, ?_⟩
  intro he j hj hj'
  obtain ⟨hq0, hr0⟩ := (add_eq_zero_iff_of_nonneg hp hr.1).mp he
  by_cases hjk : j = k
  · exact hq.2 ((mul_eq_zero.mp hq0).resolve_left hz.ne') j hj (by omega)
  · exact hr.2 hr0 j (by omega) (by omega)

lemma contrast_step (x a y b : Fin n → ℝ) (f : ℝ → ℝ) (z : ℝ) (k : ℕ) :
    contrast x a y b (fun t => (z - t) * f t) k =
      z * contrast x a y b f k + contrast x a y b f (k + 1) := by
  have aux (u c : Fin n → ℝ) :
      ∑ i, c i * ((z - u i) * f (u i)) * (-u i)^k =
       z * (∑ i, c i * f (u i) * (-u i)^k) + ∑ i, c i * f (u i) * (-u i)^(k + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  unfold contrast
  rw [aux, aux]
  ring

lemma covers_unit (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (k : ℕ) (hk : k < 2 * n) :
    Covers m p k 0 (contrast x a y b (fun _ => 1) k) := by
  have aux {u c : Fin n → ℝ} {q : ℕ → ℝ} (hu : Rule L U q u c) :
      ∑ i, c i * 1 * (-u i)^k = (-1 : ℝ)^k * q k := by
    rw [hu.exactness k hk, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow]
    ring
  unfold contrast
  rw [aux hx, aux hy]
  refine ⟨sub_nonneg.mpr (h k hk), ?_⟩
  intro he j hj hj'
  obtain rfl : j = k := by omega
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_eq_zero.mp he)

/-- Positivity for every product of linear factors with strictly positive roots.
Repeated roots are handled by indexing the factors, without requiring injectivity. -/
lemma covers_prod (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) {ι : Type} (r : ι → ℝ) (hr : ∀ j, 0 < r j) (s : Finset ι)
    (k : ℕ) (hk : k + s.card < 2 * n) :
    Covers m p k s.card (contrast x a y b (fun t => ∏ j ∈ s, (r j - t)) k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa only [card_empty, prod_empty] using covers_unit hx hy h k (by simpa using hk)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hk ⊢
    simp only [prod_insert hi, contrast_step]
    exact covers_step (hr i) (ih k (by omega)) (ih (k + 1) (by omega))

/-- A linear factor followed by an arbitrary finite family of double roots. -/
lemma covers_squares (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) {z : ℝ} (hz : 0 < z)
    (r : Fin n → ℝ) (hr : ∀ j, 0 < r j) (s : Finset (Fin n))
    (k : ℕ) (hk : k + (2 * s.card + 1) < 2 * n) :
    Covers m p k (2 * s.card + 1)
      (contrast x a y b (fun t => (z - t) * (∏ j ∈ s, (r j - t))^2) k) := by
  have hr' (j : Fin n ⊕ Fin n) : 0 < Sum.elim r r j := by
    cases j <;> apply hr
  have hc (l : ℕ) (hl : l ≤ k + 1) :=
    covers_prod hx hy h (Sum.elim r r) hr' (s.disjSum s) l (by rw [card_disjSum]; omega)
  rw [contrast_step]
  simpa only [card_disjSum, prod_disjSum, Sum.elim_inl, Sum.elim_inr, two_mul, sq] using
    covers_step hz (hc k (by omega)) (hc (k + 1) le_rfl)

/-- A reversed pair forces all moments to agree. Moreover, a strict reversal
requires an earlier node of the first rule at the second rule's pivot. -/
lemma reversed_pivot (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (i : Fin n) (hi : y i ≤ x i) :
    (∀ k, k < 2 * n → m k = p k) ∧
      (y i < x i → ∃ j, j < i ∧ x j = y i) := by
  let r : Fin n → ℝ := fun j => if j < i then x j else y j
  let s : Finset (Fin n) := univ.erase i
  let g : ℝ → ℝ := fun t => ∏ j ∈ s, (r j - t)
  let f : ℝ → ℝ := fun t => (x i - t) * (g t)^2
  have hr (j) : 0 < r j := by
    unfold r
    split
    · exact hL.trans_lt (hx.left j)
    · exact hL.trans_lt (hy.left j)
  have hcard : s.card + 1 = n := by
    simp only [s, card_erase_add_one (mem_univ i), card_univ, Fintype.card_fin]
  have hc : Covers m p 0 (2 * s.card + 1) (contrast x a y b f 0) :=
    covers_squares hx hy h (hL.trans_lt (hx.left i)) r hr s 0 (by omega)
  have hu : (∑ j, a j * f (x j)) ≤ 0 := by
    refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx.mass j).le ?_
    by_cases hj : j < i
    · have hz : g (x j) = 0 := prod_eq_zero (mem_erase.mpr ⟨hj.ne, mem_univ j⟩)
        (by simp [r, hj])
      simp [f, hz]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hx.mono.monotone (le_of_not_gt hj))) (sq_nonneg _)
  have hv (j : Fin n) (_ : j ∈ univ) : 0 ≤ b j * f (y j) := by
    refine mul_nonneg (hy.mass j).le ?_
    by_cases hj : i < j
    · have hz : g (y j) = 0 := prod_eq_zero (mem_erase.mpr ⟨hj.ne', mem_univ j⟩)
        (by simp [r, hj.not_gt])
      simp [f, hz]
    · exact mul_nonneg (sub_nonneg.mpr
        ((hy.mono.monotone (le_of_not_gt hj)).trans hi)) (sq_nonneg _)
  have hv' := sum_nonneg hv
  have eq : contrast x a y b f 0 = 0 := by
    refine le_antisymm ?_ hc.1
    simpa only [contrast, pow_zero, mul_one] using sub_nonpos.mpr (hu.trans hv')
  refine ⟨fun k hk => hc.2 eq k (Nat.zero_le _) (by omega), ?_⟩
  intro hlt
  by_contra hempty
  have hg : g (y i) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    by_cases hji : j < i
    · rw [show r j = x j by simp [r, hji]]
      exact fun e => hempty ⟨j, hji, e⟩
    · rw [show r j = y j by simp [r, hji]]
      exact hy.mono.injective.ne (ne_of_mem_erase hj)
  have hpos : 0 < b i * f (y i) :=
    mul_pos (hy.mass i) (mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero hg))
  have hp := sum_pos' hv ⟨i, mem_univ i, hpos⟩
  have hn : contrast x a y b f 0 < 0 := by
    simpa only [contrast, pow_zero, mul_one] using sub_neg.mpr (hu.trans_lt hp)
  exact hn.ne eq

/-- Global coordinatewise comparison, with no separation or smallness hypothesis. -/
theorem node_le (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (i : Fin n) : x i ≤ y i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra! hlt
    obtain ⟨j, hj, he⟩ := (reversed_pivot hL hx hy h i hlt.le).2 hlt
    exact ((ih j hj).trans_lt (hy.mono hj)).ne he

/-- Strict comparison at every node follows from a change at any observed degree. -/
theorem node_lt (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k : ℕ, k < 2 * n ∧ m k ≠ p k) (i : Fin n) :
    x i < y i := by
  by_contra! hi
  obtain ⟨k, hk, hne⟩ := hd
  exact hne ((reversed_pivot hL hx hy h i hi).1 k hk)

/-- The product indexed by all nodes except one is a strict sign test.
In particular a changed ordered vector rules out shared nodes. -/
theorem nodal_sign (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k : ℕ, k < 2 * n ∧ m k ≠ p k) (i : Fin n) :
    0 < (∏ j ∈ univ.erase i, (x j - x i)) * ∏ j, (y j - x i) := by
  let s := (univ.erase i).disjSum (univ : Finset (Fin n))
  let r := Sum.elim x y
  let f : ℝ → ℝ := fun t => (∏ j ∈ univ.erase i, (x j - t)) * ∏ j, (y j - t)
  have hr (j) : 0 < r j := by
    cases j with
    | inl k => exact hL.trans_lt (hx.left k)
    | inr k => exact hL.trans_lt (hy.left k)
  have hcard : s.card + 1 = 2 * n := by
    have hi := card_erase_add_one (mem_univ i)
    rw [card_univ, Fintype.card_fin] at hi
    unfold s
    rw [card_disjSum, card_univ, Fintype.card_fin]
    omega
  have hc : Covers m p 0 s.card (contrast x a y b f 0) := by
    simpa only [f, s, r, prod_disjSum, Sum.elim_inl, Sum.elim_inr] using
      covers_prod hx hy h r hr s 0 (by omega)
  have hp : 0 < contrast x a y b f 0 := by
    refine lt_of_le_of_ne hc.1 ?_
    obtain ⟨k, hk, hne⟩ := hd
    exact fun he => hne (hc.2 he.symm k k.zero_le (by omega))
  have hx' : (∑ j, a j * f (x j)) = a i * f (x i) := by
    refine sum_eq_single_of_mem i (mem_univ i) fun j hj hji => ?_
    have hz : (∏ k ∈ univ.erase i, (x k - x j)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji, hj⟩) (sub_self _)
    simp [f, hz]
  have hy' : (∑ j, b j * f (y j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hz : (∏ k, (y k - y j)) = 0 := prod_eq_zero hj (sub_self _)
    simp [f, hz]
  simp only [contrast, pow_zero, mul_one, hx', hy', sub_zero] at hp
  exact (mul_pos_iff_of_pos_left (hx.mass i)).mp hp

/-- Two samples of a nodal product have nonnegative product if none of
its roots lies strictly between the sample points. -/
lemma pair_nonneg (u : Fin n → ℝ) (s : Finset (Fin n)) (v w : ℝ) (hvw : v ≤ w)
    (h : ∀ k ∈ s, u k ≤ v ∨ w ≤ u k) :
    0 ≤ (∏ k ∈ s, (u k - v)) * (∏ k ∈ s, (u k - w)) := by
  rw [← prod_mul_distrib]
  refine prod_nonneg fun k hk => ?_
  rcases h k hk with hl | hr
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (sub_nonpos.mpr (hl.trans hvw))
  · exact mul_nonneg (sub_nonneg.mpr (hvw.trans hr)) (sub_nonneg.mpr hr)

/-- Every open gap between consecutive nodes of the first rule
contains a node of the second. -/
theorem gap_witness (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k : ℕ, k < 2 * n ∧ m k ≠ p k)
    (i j : Fin n) (hij : i.val + 1 = j.val) :
    ∃ k, x i < y k ∧ y k < x j := by
  by_contra hnone
  have hlt : i < j := by omega
  have hxij := hx.mono hlt
  let s := (univ.erase i).erase j
  let f : ℝ → ℝ := fun t => (∏ k ∈ s, (x k - t)) * ∏ k, (y k - t)
  have hi := nodal_sign hL hx hy h hd i
  have hj := nodal_sign hL hx hy h hd j
  have hji' : j ∈ univ.erase i := mem_erase.mpr ⟨hlt.ne', mem_univ _⟩
  have hij' : i ∈ univ.erase j := mem_erase.mpr ⟨hlt.ne, mem_univ _⟩
  rw [← mul_prod_erase _ _ hji', mul_assoc] at hi
  rw [← mul_prod_erase _ _ hij', erase_right_comm, mul_assoc] at hj
  have hpos : 0 < f (x i) := (mul_pos_iff_of_pos_left (sub_pos.mpr hxij)).mp hi
  have hneg : f (x j) < 0 := by
    by_contra! hnj
    exact hj.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxij.le) hnj)
  apply (mul_neg_of_pos_of_neg hpos hneg).not_ge
  unfold f
  rw [mul_mul_mul_comm]
  refine mul_nonneg (pair_nonneg x s _ _ hxij.le ?_) (pair_nonneg y univ _ _ hxij.le ?_)
  · intro k _
    rcases le_or_gt k i with hl | hr
    · exact Or.inl (hx.mono.monotone hl)
    · exact Or.inr (hx.mono.monotone (by omega))
  · intro k _
    rcases le_or_gt (y k) (x i) with hl | hr
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt (fun hjk => hnone ⟨k, hr, hjk⟩))

/-- Together with `node_lt`, the opposite bound gives strict interlacing. -/
theorem node_gap (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k : ℕ, k < 2 * n ∧ m k ≠ p k)
    (i j : Fin n) (hij : i < j) : y i < x j := by
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    let l : Fin n := ⟨i.val + 1, by omega⟩
    have hl : i.val + 1 = l.val := rfl
    obtain ⟨k, hki, hkl⟩ := gap_witness hL hx hy h hd i l hl
    have hik : i ≤ k := le_of_not_gt (fun hk => hki.not_ge (ih k hk i hk).le)
    exact ((hy.mono.monotone hik).trans_lt hkl).trans_le (hx.mono.monotone (by omega))

end Prony
