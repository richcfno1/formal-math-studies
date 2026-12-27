import Technology

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

/-- Resolvent equation in marginal log values. -/
def Resolves (A : Tech J) (c : J → ℝ) (d : ℝ) (q : J → ℝ) : Prop :=
  q = c + d • A q

def gapMap (A : Tech J) (d : ℝ) : Tech J := LinearMap.id - d • A

omit [Fintype J] [Nonempty J] in
theorem gap_eq : gapMap A d q = c ↔ Resolves A c d q := by
  change q - d • A q = c ↔ _
  exact sub_eq_iff_eq_add

omit [Nonempty J] in
theorem min_estimate (hA : Interior A) (hd : Patient d) (h : Resolves A c d q)
    (j : J) (hj : ∀ k, q j ≤ q k) (hn : q j ≤ 0) : c j ≤ (1-d)*q j := by
  have e : q j = c j + d * A q j := congrFun h j
  linarith [mul_le_mul_of_nonneg_left (row_bound hA q j hj hn) hd.1.le]

theorem kernel_sign (hA : Interior A) (hd : Patient d) (h : gapMap A d q = 0) :
    0 ≤ q := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ q univ_nonempty
  have mn (k : J) := hj k (mem_univ k)
  have hj0 : 0 ≤ q j := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr hd.2) hn).not_ge
      (min_estimate hA hd (gap_eq.mp h) j mn hn.le)
  exact fun k => hj0.trans (mn k)

theorem gap_injective (hA : Interior A) (hd : Patient d) :
    Function.Injective (gapMap A d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact le_antisymm (neg_nonneg.mp (kernel_sign hA hd (q := -v) (by simp [hv])))
    (kernel_sign hA hd hv)

theorem shadow_unique (hA : Interior A) (hd : Patient d) {w : J → ℝ}
    (h : Resolves A c d q) (g : Resolves A c d w) : q = w :=
  gap_injective hA hd ((gap_eq.mpr h).trans (gap_eq.mpr g).symm)

theorem shadow_exists (hA : Interior A) (c : J → ℝ) (hd : Patient d) :
    ∃ q, Resolves A c d q := by
  obtain ⟨q,hq⟩ := LinearMap.injective_iff_surjective.mp (gap_injective hA hd) c
  exact ⟨q, gap_eq.mp hq⟩

theorem shadow_positive (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (h : Resolves A c d q) : Positive q := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ q univ_nonempty
  have mn (k : J) := hj k (mem_univ k)
  have hj0 : 0 < q j := by
    by_contra! hn
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hd.2).le hn).not_gt
      ((hc j).trans_le (min_estimate hA hd h j mn hn))
  exact fun k => hj0.trans_le (mn k)

theorem premium_positive (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (h : Resolves A c d q) (j : J) : 0 < q j - c j := by
  have e : q j = c j + d * A q j := congrFun h j
  linarith [mul_pos hd.1 (acts_positive hA (shadow_positive hA hc hd h) j)]

end Commons
