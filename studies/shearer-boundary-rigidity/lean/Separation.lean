import Annulus

/-!
# Unweighted separation in terms of the first root and diameter

The order-only bounds follow by two elementary estimates. A shortest path
has at most n vertices, and the first positive root is at least 1/n.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

theorem union_bound (hp : ∀ i, 0 ≤ p i) (hs : Closed G p S) :
    1 - ∑ i ∈ S, p i ≤ Z G p S := by
  induction S using Finset.induction_on with
  | empty => simp [Z_empty]
  | @insert i S hi ih =>
    have hcl : Closed G p S := fun T ht => hs T (ht.trans (subset_insert _ _))
    have ha : Closed G p (away G S i) := fun T ht => hcl T (ht.trans (away_sub _ _ _))
    have ha1 := Z_anti hp ha (empty_subset _)
    rw [Z_empty] at ha1
    rw [sum_insert hi, Z_insert G p hi]
    linarith only [ih hcl, mul_le_of_le_one_right (hp i) ha1]

variable [Fintype V] {b : ℝ} {z : ℂ} {D : ℕ}

def I (G : SimpleGraph V) (z : ℂ) : ℂ := Z G (fun _ => z) univ

def First (G : SimpleGraph V) (b : ℝ) : Prop :=
  0 < b ∧ I G b = 0 ∧ ∀ z : ℂ, I G z = 0 → z ≠ (b : ℂ) → b < ‖z‖

omit [DecidableEq V] in
theorem real_eval (G : SimpleGraph V) (x : ℝ) :
    I G x = (Z G (fun _ => x) univ : ℝ) := by
  simp only [I, Z, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_prod,
    Complex.ofReal_neg, Complex.ofReal_zero]

omit [DecidableEq V] in
theorem normalized_root (hb : 0 < b) (hz : I G z = 0) (hne : z ≠ b) :
    z / (b : ℂ) ≠ 1 ∧ Z G (ray (fun _ => b) (z/b)) univ = 0 := by
  have hb0 := Complex.ofReal_ne_zero.mpr hb.ne'
  exact ⟨mt (div_eq_one_iff_eq hb0).mp hne, by unfold ray; simp only [div_mul_cancel₀ _ hb0]; exact hz⟩

theorem constant_first (hc : G.Connected) (hb : Boundary G (fun _ => b)) : First G b := by
  obtain ⟨i⟩ := hc.nonempty
  have hpos := hb.1 i
  refine ⟨hpos, by rw [real_eval,hb.2.1,Complex.ofReal_zero], ?_⟩
  intro z hz hne
  obtain ⟨ht,htz⟩ := normalized_root hpos hz hne
  have h := ray_outside hb ht htz i
  rw [norm_div, Complex.norm_of_nonneg hpos.le, lt_div_iff₀ hpos, one_mul] at h
  exact h

theorem first_exists (hc : G.Connected) : ∃ b, First G b := by
  obtain ⟨b,_,hb⟩ := boundary_exists hc (w := fun _ => 1) (fun _ => zero_lt_one)
  simp only [mul_one] at hb
  exact ⟨b,constant_first hc hb⟩

omit [DecidableEq V] in
theorem first_unique {a : ℝ} (ha : First G a) (hb : First G b) : a = b := by
  by_contra h
  have h1 := ha.2.2 b hb.2.1 (mt Complex.ofReal_inj.mp (Ne.symm h))
  have h2 := hb.2.2 a ha.2.1 (mt Complex.ofReal_inj.mp h)
  rw [Complex.norm_of_nonneg hb.1.le] at h1
  rw [Complex.norm_of_nonneg ha.1.le] at h2
  exact h1.not_ge h2.le

theorem first_boundary (hc : G.Connected) (hb : First G b) :
    Boundary G (fun _ => b) := by
  obtain ⟨a,_,ha⟩ := boundary_exists hc (w := fun _ => 1) (fun _ => zero_lt_one)
  simp only [mul_one] at ha
  rwa [first_unique hb (constant_first hc ha)]

theorem first_size (hc : G.Connected) (hb : First G b) :
    1 ≤ (Fintype.card V : ℝ) * b := by
  have h := first_boundary hc hb
  have he := union_bound (fun i => (h.1 i).le) (boundary_closed h univ)
  rwa [sum_const, nsmul_eq_mul, card_univ, h.2.1, sub_nonpos] at he

theorem complex_separation (hc : G.Connected) (hd : ∀ i j, G.dist i j ≤ D)
    (hb : First G b) (hz : I G z = 0) (hne : z ≠ b) :
    b^(D+3) ≤ 36 * (Fintype.card V : ℝ)^3 * (‖z‖ - b) := by
  obtain ⟨ht,htz⟩ := normalized_root hb.1 hz hne
  have he := weighted_gap hc hd (first_boundary hc hb) hb.1 (fun _ => le_rfl) ht htz
  rw [norm_div, Complex.norm_of_nonneg hb.1.le] at he
  have h := mul_le_mul_of_nonneg_right he hb.1.le
  rwa [mul_assoc (36 * _), sub_mul, div_mul_cancel₀ _ hb.1.ne', one_mul, ← pow_succ] at h

theorem reciprocal_separation (hc : G.Connected) (hd : ∀ i j, G.dist i j ≤ D)
    (hb : First G b) (hz : I G z = 0) (hne : z ≠ b) :
    √(b^(D+1)) * ‖z‖ ≤ 2 * (Fintype.card V : ℝ) * ‖z - b‖ := by
  obtain ⟨ht,htz⟩ := normalized_root hb.1 hz hne
  have h := first_boundary hc hb
  have hpos := hb.1
  have ha := return_pair (diameter_returns hc hd h hpos (fun _ => le_rfl))
  obtain ⟨i⟩ := hc.nonempty
  have he := pair_local h ha (by positivity) ht htz i
  have hz0 := norm_pos_iff.mp (hb.1.trans (hb.2.2 z hz hne))
  rw [card_univ, one_div, inv_div, div_sub_one hz0, norm_div,
    norm_sub_rev, ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr hz0)] at he
  exact he

omit [DecidableEq V] in
theorem order_distance (hc : G.Connected) (i j : V) : G.dist i j ≤ Fintype.card V - 1 := by
  obtain ⟨w,hw⟩ := (hc i j).exists_walk_length_eq_dist
  have h := (w.isPath_of_length_eq_dist hw).length_lt
  omega

theorem order_separation (hc : G.Connected) (hb : First G b) (hz : I G z = 0)
    (hne : z ≠ b) :
    1 ≤ 36 * (Fintype.card V : ℝ)^(Fintype.card V + 5) * (‖z‖ - b) := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr hc.nonempty
  have h := complex_separation hc (order_distance hc) hb hz hne
  rw [show Fintype.card V - 1 + 3 = n + 2 by unfold n at *; omega] at h
  have h1 := one_le_pow₀ (first_size hc hb) (n := n+2)
  rw [mul_pow] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [show Fintype.card V + 5 = n + 2 + 3 from rfl, pow_add]
  exact le_of_eq (by ring)

end Shearer
