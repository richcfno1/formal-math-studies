import Frontier

/-! Only the largest admissible list of size at most half is needed. -/
namespace RankRisk
open Finset
noncomputable section
variable {n k j : ℕ} {d c : ℝ}

def Admissible (n : ℕ) (d : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ d ≤ (n-k : ℕ) * u n

def Phase (n : ℕ) (d : ℝ) (k : ℕ) : Prop :=
  Admissible n d k ∧ k ≤ n/2 ∧ (k = n/2 ∨ (n-(k+1) : ℕ) * u n < d)

theorem phase_exists (hn : 2 ≤ n) (hu : d ≤ (n - 1 : ℕ) * u n) : ∃ k, Phase n d k := by
  classical
  let s := (range (n/2+1)).filter (Admissible n d)
  have hs : s.Nonempty := ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨by omega,by omega,hu⟩⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s id hs
  obtain ⟨hr,ha⟩ := mem_filter.mp hk
  have hkn := mem_range.mp hr
  refine ⟨k,ha,by omega,or_iff_not_imp_left.mpr fun h => ?_⟩
  by_contra! he
  have hne : k+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),⟨by omega,by omega,he⟩⟩
  exact Nat.not_succ_le_self _ (hm _ hne)

theorem score_ratio (ha : Admissible n d k) :
    score n k d = u n + d^2 * n / ((k : ℝ) * (n-k)) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast ha.1
  have hnk : (k : ℝ) < n := by exact_mod_cast ha.2.1
  rw [score, Nat.cast_sub ha.2.1.le]
  have hh := sub_pos.mpr hnk
  field_simp
  ring

theorem phase_min (hk : Phase n d k) (hj : Admissible n d j) :
    score n k d ≤ score n j d := by
  have : NeZero n := ⟨by have := hj.2.1; omega⟩
  have hor : (j ≤ k ∧ k+j ≤ n) ∨ (k ≤ j ∧ n ≤ k+j) := by
    have hh := hk.2.1
    rcases le_total j k with h | h
    · exact Or.inl ⟨h,by omega⟩
    by_cases he : j = k
    · exact Or.inl ⟨he.le,by omega⟩
    rcases hk.2.2 with ht | ht
    · exact Or.inr ⟨h,by omega⟩
    exact False.elim (ht.not_ge (hj.2.2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) flat_pos.le)))
  have hp : (j : ℝ) * (n - (j : ℝ)) ≤ k * ((n : ℝ) - k) := by
    rcases hor with ⟨a,b⟩ | ⟨a,b⟩
    · have ha : (j : ℝ) ≤ k := by exact_mod_cast a
      have hb : (k : ℝ) + j ≤ n := by exact_mod_cast b
      nlinarith
    · have ha : (k : ℝ) ≤ j := by exact_mod_cast a
      have hb : (n : ℝ) ≤ k + (j : ℝ) := by exact_mod_cast b
      nlinarith
  rw [score_ratio hk.1, score_ratio hj]
  exact add_le_add_right (div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (mul_pos (Nat.cast_pos.mpr hj.1) (sub_pos.mpr (by exact_mod_cast hj.2.1))) hp) _

theorem phase_criterion (hk : Phase n d k) :
    Feasible n d c ↔ 0 ≤ d ∧ score n k d ≤ c ∧ c ≤ u n + d := by
  constructor
  · rintro ⟨hd,hc,j,hj,hjn,hu,hlo⟩
    exact ⟨hd,(phase_min hk ⟨hj,hjn,hu⟩).trans hlo,hc⟩
  · rintro ⟨hd,hlo,hc⟩
    exact ⟨hd,hc,k,hk.1.1,hk.1.2.1,hk.1.2.2,hlo⟩

theorem attainable_interval (hn : 2 ≤ n) (hd : 0 ≤ d) (hk : Phase n d k) (c : ℝ) :
    (∃ (Y : Type) (_ : Fintype Y) (E : Experiment n Y),
      MinLoss (joint E) d ∧ cost E energy = c) ↔ score n k d ≤ c ∧ c ≤ u n + d := by
  have : NeZero n := ⟨by omega⟩
  rw [collision_frontier hn,phase_criterion hk,and_iff_right hd]

end
end RankRisk
