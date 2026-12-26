import Small

/-!
# Exact rounding for complete joins

A coloring assigns a red fraction to each class. The expected number
of monochromatic pairs in a transversal is at least one. In particular
the best whole-class cut is optimal even against arbitrary splits.
-/

namespace OddCut

open Finset
noncomputable section

def matchProb (x y : ℝ) : ℝ := x*y + (1-x)*(1-y)
def minority (x : ℝ) : ℝ := min x (1-x)

theorem match_min {x y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    minority x ≤ matchProb x y := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left x (1-x)) hy
  have h2 := mul_le_mul_of_nonneg_right (min_le_right x (1-x)) (sub_nonneg.mpr hy')
  unfold minority matchProb
  linarith

theorem match_conflict {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : decide (x ≤ 1-x) = decide (y ≤ 1-y)) :
    1 ≤ matchProb x y + minority x + minority y := by
  unfold matchProb minority
  by_cases h : x ≤ 1-x
  · have h' : y ≤ 1-y := by simpa [h] using he
    rw [min_eq_left h, min_eq_left h']
    linarith [mul_nonneg hx hy]
  · have h' : ¬ y ≤ 1-y := by simpa [h] using he
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]
    linarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem transversal (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 ≤ ∑ i, matchProb (p i) (p (nx i)) := by
  obtain ⟨i,hi⟩ := odd_conflict (fun k => decide (p k ≤ 1-p k))
  have h1 := match_conflict (hp i).1 (hp i).2 (hp (nx i)).1 (hp (nx i)).2 hi
  have h2 := match_min (x := p i) (hp (pv i)).1 (hp (pv i)).2
  have h3 := match_min (x := p (nx i)) (hp (nx (nx i))).1 (hp (nx (nx i))).2
  have he (k : I) : 0 ≤ matchProb (p k) (p (nx k)) :=
    (le_min (hp k).1 (sub_nonneg.mpr (hp k).2)).trans (match_min (hp _).1 (hp _).2)
  rw [around _ i, nx_pv]
  unfold matchProb at h1 h2 h3 ⊢
  have h4 := he (nx (nx i))
  have h5 := he (pv (pv i))
  unfold matchProb at h4 h5
  linarith

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d r : ℝ} {a : V → I}

theorem join_cap (h : RingModel w A a d) (i : I) :
    distance w A ≤ size w a i * size w a (nx i) :=
  (distance_le w A _).trans ((seam_loss h i).trans_le (sub_nonneg.mp (hole_pos h i)))

theorem fraction_identity (h : RingModel w (full a) a d) (hd : 0 < low d)
    (b : V → Bool) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ i, arc w (full a) a b i =
      size w a i * size w a (nx i) * matchProb (p i) (p (nx i)) := by
  let p := fun i => mass w (piece a b i true) / size w a i
  have hp (i : I) : 0 < size w a i := hd.trans_le (mass_large h i)
  have he (i : I) : mass w (piece a b i true) = size w a i * p i :=
    (mul_div_cancel₀ _ (hp i).ne').symm
  have he' (i : I) : mass w (piece a b i false) = size w a i * (1-p i) := by
    rw [mul_sub, mul_one, ← he]
    have hh := piece_sum w a b i true
    change mass w (piece a b i true) + mass w (piece a b i false) = _ at hh
    linarith
  refine ⟨p, fun i => ⟨div_nonneg (mass_nonneg h.prob _) (hp i).le, ?_⟩,fun i => ?_⟩
  · apply (div_le_iff₀ (hp i)).mpr
    rw [one_mul]
    linarith [piece_sum w a b i true, mass_nonneg h.prob (piece a b i (!true))]
  · have hl (t : Bool) :
        link w (full a) (piece a b i t) (piece a b (nx i) t) =
          mass w (piece a b i t) * mass w (piece a b (nx i) t) :=
      full_link h.prob (near_next i) (fun _ hx => hx.1) (fun _ hy => hy.1)
    rw [arc,joint_pieces _ _ _ _ _ _ true, hl, hl]
    simp only [Bool.not_true,he,he',matchProb]
    ring

theorem full_criterion (h : RingModel w (full a) a d) (hd : 0 < low d) (hr : 0 ≤ r) :
    r ≤ distance w (full a) ↔ ∀ i, r ≤ size w a i * size w a (nx i) := by
  refine ⟨fun he i => he.trans (join_cap h i), fun he => ?_⟩
  obtain ⟨b,hb⟩ := distance_attained w (full a)
  obtain ⟨p,hp,hu⟩ := fraction_identity h hd b
  rw [← hb, loss_eq h]
  calc
    r ≤ r * ∑ i, matchProb (p i) (p (nx i)) :=
      le_mul_of_one_le_right hr (transversal p hp)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [hu]
      exact mul_le_mul_of_nonneg_right (he i)
        ((le_min (hp i).1 (sub_nonneg.mpr (hp i).2)).trans (match_min (hp _).1 (hp _).2))

end
end OddCut
