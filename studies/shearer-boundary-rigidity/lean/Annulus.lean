import Reinsert

/-! # From an exclusion disk in reciprocal coordinates to a modulus gap -/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

theorem reciprocal_identity {t : ℂ} (ht : t ≠ 0) :
    ‖1 / t - 1‖ ^ 2 * ‖t‖ ^ 2 = (‖t‖ - 1)^2 + 2 * (‖t‖ - t.re) := by
  rw [← mul_pow, ← norm_mul, sub_mul, div_mul_cancel₀ _ ht, one_mul, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  have h := Complex.sq_norm t
  rw [Complex.normSq_apply] at h
  linarith only [h]

theorem annulus_scalar {a c n : ℝ} {t : ℂ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hn : 1 ≤ n) (hr : 1 ≤ ‖t‖)
    (hl : c ≤ 2 * n * ‖1/t - 1‖)
    (hph : 4 * n * (‖t‖ - 1) ≤ c → (‖t‖ - t.re) * a ≤ 4 * ‖t‖ * (‖t‖ - 1) * n) :
    a * c^2 ≤ 36 * n^3 * (‖t‖ - 1) := by
  have hn0 := zero_lt_one.trans_le hn
  have hr0 := zero_lt_one.trans_le hr
  have hd := sub_nonneg.mpr hr
  by_cases hs : 4 * n * (‖t‖ - 1) ≤ c
  · have hy : a * ‖1/t - 1‖ ^ 2 ≤ 9 * n * (‖t‖ - 1) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr0)
      rw [mul_assoc a, reciprocal_identity (norm_pos_iff.mp hr0)]
      have h1 : a * (‖t‖ - 1) ^ 2 ≤ n * ‖t‖ * (‖t‖ - 1) := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (ha1.trans hn) (sub_le_self _ zero_le_one) hd hn0.le) hd
      have h2 := mul_le_mul_of_nonneg_left (show ‖t‖ ≤ ‖t‖ ^ 2 by nlinarith)
        (show 0 ≤ n * (‖t‖ - 1) from mul_nonneg hn0.le hd)
      linarith only [h1, h2, hph hs]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hl 2) ha.le,
      mul_le_mul_of_nonneg_left hy (sq_nonneg n)]
  · have h1 : a * c ^ 2 ≤ c := by nlinarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg c)]
    have h2 : n ≤ n^3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_left hn0.le (by nlinarith)
    exact h1.trans ((not_le.mp hs).le.trans (mul_le_mul_of_nonneg_right (by linarith) hd))

variable [Fintype V] {c : ℝ} {u : V} {t : ℂ}

theorem peak_phase (hb : Boundary G p) (h : PairTest G p c) (hc : 0 < c)
    (hu : Peak G p u) (hr : 1 ≤ ‖t‖)
    (hz : Z G (ray p t) univ = 0) (hs : 4 * ((univ : Finset V).card : ℝ) * (‖t‖-1) ≤ c) :
    (‖t‖ - t.re) * p u ≤ 4 * ‖t‖ * (‖t‖-1) * (univ : Finset V).card := by
  let A := (univ : Finset V).erase u
  let w := fun i => ‖t‖ * p i
  have hr0 := zero_lt_one.trans_le hr
  have hi : Interior G w A := by
    intro T ht
    exact lt_of_lt_of_le (div_pos (mul_pos (pow_pos hr0 _) (boundary_interior hb u _ ht))
      (by norm_num)) (peak_positive hb h hc hu hr hs ht)
  have hn (i : V) : ‖ray p t i‖ ≤ w i := by
    simp [ray, w, abs_of_pos (hb.1 i)]
  have hph := phase (fun i => mul_nonneg hr0.le (hb.1 i).le) hn
    (notMem_erase u univ) hi (by rwa [insert_erase (mem_univ _)])
  rw [insert_erase (mem_univ _), ray, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re, ← sub_mul] at hph
  have hf := radial_full (boundary_closed hb _) hc (full_tail hb h) hb.2.1 hr hs
  have hmass := mul_le_mul_of_nonneg_left (peak_mass hu)
    (show 0 ≤ 2 * ‖t‖ ^ (univ : Finset V).card * (‖t‖-1) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  have ha := peak_positive hb h hc hu hr hs (Subset.rfl : A ⊆ A)
  have hmul := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm t)) (hb.1 u).le)
  have hq := boundary_interior hb u _ Subset.rfl
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hr0 A.card) hq)
  have he : ‖t‖ ^ (univ : Finset V).card = ‖t‖ ^ A.card * ‖t‖ := by
    rw [← pow_succ, show A.card + 1 = (univ : Finset V).card from
      card_erase_add_one (mem_univ u)]
  rw [he] at hf hmass
  unfold A at *
  linarith only [hph,hf,hmass,hmul]

theorem ray_outside (hb : Boundary G p) (hne : t ≠ 1) (hz : Z G (ray p t) univ = 0)
    (i : V) : 1 < ‖t‖ := by
  by_contra! h
  have hle (j : V) : ‖ray p t j‖ ≤ p j := by
    rw [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb.1 j)]
    exact mul_le_of_le_one_left (hb.1 j).le h
  have he := congrFun (boundary_unique hb hle hz) i
  exact hne (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hb.1 i).ne')
    (show t * (p i : ℂ) = 1 * p i by rw [one_mul]; exact he))

theorem pair_local (hb : Boundary G p) (h : PairTest G p c) (hc : 0 < c)
    (hne : t ≠ 1) (hz : Z G (ray p t) univ = 0) (i : V) :
    c ≤ 2 * ((univ : Finset V).card : ℝ) * ‖1/t - 1‖ := by
  have hneV : (univ : Finset V).Nonempty := ⟨i,mem_univ i⟩
  have hm : 0 < mass (Z G p) univ 1 := by
    rw [mass_one]
    exact sum_pos (fun j _ => boundary_interior hb j _ Subset.rfl) hneV
  exact local_gap (boundary_closed hb _) hc (full_tail hb h) hb.2.1 hm
    (card_pos.mpr hneV) (norm_pos_iff.mp (zero_lt_one.trans (ray_outside hb hne hz i))) hne hz

theorem pair_gap (hb : Boundary G p) (h : PairTest G p c) (hc : 0 < c) (hc1 : c ≤ 1)
    (hu : Peak G p u) (hne : t ≠ 1) (hz : Z G (ray p t) univ = 0) :
    p u * c^2 ≤ 36 * (Fintype.card V : ℝ)^3 * (‖t‖ - 1) := by
  have hn : (1 : ℝ) ≤ (univ : Finset V).card := by
    exact_mod_cast (card_pos.mpr (show (univ : Finset V).Nonempty from ⟨u,mem_univ u⟩))
  have hr := (ray_outside hb hne hz u).le
  rw [← card_univ]
  exact annulus_scalar (hb.1 u) (boundary_unit hb u) hc hc1 hn hr
    (pair_local hb h hc hne hz u) (peak_phase hb h hc hu hr hz)

theorem weighted_gap (hc : G.Connected) {D : ℕ} (hd : ∀ i j, G.dist i j ≤ D)
    (hb : Boundary G p) {m : ℝ} (hm : 0 < m) (hp : ∀ i, m ≤ p i)
    (hne : t ≠ 1) (hz : Z G (ray p t) univ = 0) :
    m^(D+2) ≤ 36 * (Fintype.card V : ℝ)^3 * (‖t‖ - 1) := by
  let _ := hc.nonempty
  obtain ⟨u,_,hu⟩ := univ.exists_max_image (fun i => Z G p (univ.erase i)) univ_nonempty
  have h := return_pair (diameter_returns hc hd hb hm hp)
  have h1 : m^(D+1) ≤ 1 := pow_le_one₀ hm.le ((hp u).trans (boundary_unit hb u))
  have hgap := pair_gap hb h (by positivity) (Real.sqrt_le_one.mpr h1)
    (u := u) (fun i => hu i (mem_univ i)) hne hz
  rw [Real.sq_sqrt (by positivity)] at hgap
  rw [pow_succ' m (D+1)]
  exact (mul_le_mul_of_nonneg_right (hp u) (by positivity)).trans hgap

end Shearer
