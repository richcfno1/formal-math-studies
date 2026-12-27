import Coordinates

/-! Largest occupied fibers in each part control the deletion profile.
The two ends correspond to flat occupancy and isolated pair collisions. -/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {p : D → V}

def Peaks (H : Finset (D → V)) (p : D → V) : Prop :=
  ∀ i, p i ∈ side H i ∧ ∀ v, deg H i v ≤ deg H i (p i)

def top (H : Finset (D → V)) (p : D → V) (i : D) : ℝ := deg H i (p i)
def total (H : Finset (D → V)) (p : D → V) : ℝ := ∑ i, top H p i

def Flat (H : Finset (D → V)) : Prop :=
  ∀ i v, v ∈ side H i → ∀ z, z ∈ side H i → deg H i v = deg H i z

def Sparse (H : Finset (D → V)) : Prop :=
  ∀ i, (∀ v, deg H i v ≤ 2) ∧ ∀ v z, 1 < deg H i v → 1 < deg H i z → v=z

omit [Fintype D] in
theorem outside_zero (hv : v ∉ side H i) : deg H i v = 0 := by
  have he : slice H i v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hv ((mem_slice.mp hx).2 ▸ in_side (mem_slice.mp hx).1 i)
  simp [deg,he]

omit [Fintype D] in
theorem peaks_exist (hn : H.Nonempty) : ∃ p, Peaks H p := by
  obtain ⟨x,hx⟩ := hn
  have he (i : D) : ∃ v ∈ side H i, ∀ z, deg H i z ≤ deg H i v := by
    obtain ⟨v,hv,hmax⟩ := exists_max_image (side H i) (deg H i) ⟨x i,in_side hx i⟩
    refine ⟨v,hv,fun z => ?_⟩
    by_cases hz : z ∈ side H i
    · exact hmax z hz
    · rw [outside_zero hz]
      exact deg_nonneg _ _ _
  choose p hp using he
  exact ⟨p,hp⟩

omit [Fintype D] in
theorem top_pos (hk : Peaks H p) (i : D) : 1 ≤ top H p i := deg_pos (hk i).1

theorem total_unique {p' : D → V} (h : Peaks H p) (h' : Peaks H p') :
    total H p = total H p' :=
  sum_congr rfl fun i _ => le_antisymm ((h' i).2 _) ((h i).2 _)

theorem total_lower (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    (H.card:ℝ)+q ≤ total H p := by
  obtain ⟨x,hx⟩ := hn
  have he := count_scan hf hs (hs hx)
  rw [ite_eq_left hx] at he
  rw [← he]
  exact sum_le_sum fun i _ => (hk i).2 (x i)

theorem total_flat (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    total H p = (H.card:ℝ)+q ↔ Flat H := by
  have he (x) (hx : x ∈ H) : score (deg H) x = (H.card:ℝ)+q := by
    rw [count_scan hf hs (hs hx),ite_eq_left hx]
  constructor
  · intro ht
    have hu (i : D) (v) (hv : v ∈ side H i) : deg H i v = top H p i := by
      obtain ⟨x,hx,rfl⟩ := side_witness hv
      exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ => (hk j).2 (x j))).mp
        ((he x hx).trans ht.symm) i (mem_univ i)
    exact fun i v hv z hz => (hu i v hv).trans (hu i z hz).symm
  · intro h
    obtain ⟨x,hx⟩ := hn
    rw [← he x hx]
    exact sum_congr rfl fun i _ => h i _ (hk i).1 _ (in_side hx i)

def collisions (H : Finset (D → V)) (i : D) : ℝ :=
  ∑ v ∈ side H i, deg H i v * (deg H i v - 1)

theorem collision_total (hf : Family q F) (hs : H ⊆ F) :
    ∑ i, collisions H i = (H.card:ℝ)*(H.card-1) := by
  have h := pair_sum H (fun i v => deg H i v - 1)
  unfold collisions
  rw [h]
  have he (x) (hx : x ∈ H) : score (fun i v => deg H i v - 1) x = H.card-1 := by
    have hu := count_scan hf hs (hs hx)
    rw [score,ite_eq_left hx] at hu
    rw [score,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,dimension hf,hu]
    ring
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

omit [Fintype D] in
theorem collision_bound (hk : Peaks H p) (i : D) :
    2*(top H p i - 1) ≤ collisions H i := by
  have hsq : 2*(top H p i - 1) ≤ top H p i * (top H p i - 1) := by
    rcases (top_pos hk i).eq_or_lt with h|h
    · rw [← h]
      norm_num
    have ht : 2 ≤ top H p i := by
      unfold top deg at h ⊢
      exact_mod_cast Nat.succ_le_iff.mpr (show 1 < (slice H i (p i)).card by exact_mod_cast h)
    exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h.le)
  exact hsq.trans (single_le_sum (f := fun v => deg H i v * (deg H i v - 1))
    (fun v hv => mul_nonneg (deg_nonneg _ _ _) (sub_nonneg.mpr (deg_pos hv))) (hk i).1)

omit [Fintype D] in
theorem collision_exact (hk : Peaks H p) (i : D) :
    2*(top H p i - 1) = collisions H i ↔
      (∀ v, deg H i v ≤ 2) ∧ ∀ v z, 1 < deg H i v → 1 < deg H i z → v=z := by
  classical
  have he := add_sum_erase (side H i) (fun v => deg H i v * (deg H i v - 1)) (hk i).1
  have hz : ∀ v ∈ (side H i).erase (p i), 0 ≤ deg H i v * (deg H i v-1) :=
    fun v hv => mul_nonneg (deg_nonneg _ _ _) (sub_nonneg.mpr (deg_pos (mem_erase.mp hv).2))
  unfold collisions top
  rw [← he]
  constructor
  · intro h
    have h₁ := sum_nonneg hz
    have hm : deg H i (p i) ≤ 2 := by
      by_contra! hgt
      nlinarith [mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (show 1 < deg H i (p i) by linarith))]
    have h₂ : 2*(deg H i (p i) - 1) ≤ deg H i (p i)*(deg H i (p i)-1) := by
      rcases (deg_pos (hk i).1).eq_or_lt with h'|h'
      · rw [← h'];norm_num
      have ht : 2 ≤ deg H i (p i) := by
        unfold deg at h' ⊢
        exact_mod_cast Nat.succ_le_iff.mpr (show 1 < (slice H i (p i)).card by exact_mod_cast h')
      exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h'.le)
    have h₃ := h₁.antisymm (by linarith)
    have hn (v) (hv : 1 < deg H i v) : v = p i := by
      by_contra hne
      have hc : v ∈ side H i := by
        by_contra h'
        rw [outside_zero h'] at hv
        linarith
      have hh := (sum_eq_zero_iff_of_nonneg hz).mp h₃.symm v (mem_erase.mpr ⟨hne,hc⟩)
      exact (mul_pos (by linarith : 0 < deg H i v) (sub_pos.mpr hv)).ne' hh
    exact ⟨fun v => ((hk i).2 v).trans hm,fun v z hv hz => (hn v hv).trans (hn z hz).symm⟩
  · rintro ⟨hm,hn⟩
    rw [sum_eq_zero (fun v hv => ?_),add_zero]
    · rcases (deg_pos (hk i).1).eq_or_lt with h'|h'
      · rw [← h'];norm_num
      have ht : 2 ≤ deg H i (p i) := by
        unfold deg at h' ⊢
        exact_mod_cast Nat.succ_le_iff.mpr (show 1 < (slice H i (p i)).card by exact_mod_cast h')
      rw [le_antisymm ht (hm _)]
    · have hv' := deg_pos (mem_erase.mp hv).2
      have hh : deg H i v = 1 := by
        by_contra hne
        have hgt := hv'.lt_of_ne (Ne.symm hne)
        exact (mem_erase.mp hv).1 (hn _ _ hgt (hgt.trans_le ((hk i).2 v)))
      rw [hh,sub_self,mul_zero]

theorem total_upper (hf : Family q F) (hs : H ⊆ F) (hk : Peaks H p) :
    total H p ≤ q+1+(H.card:ℝ)*(H.card-1)/2 := by
  have h := sum_le_sum (s := univ) fun i _ => collision_bound hk i
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,dimension hf,
    collision_total hf hs] at h
  unfold total
  linarith

theorem total_sparse (hf : Family q F) (hs : H ⊆ F) (hk : Peaks H p) :
    total H p = q+1+(H.card:ℝ)*(H.card-1)/2 ↔ Sparse H := by
  have he : (∑ i, 2*(top H p i-1)) = 2*(total H p-(q+1)) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,dimension hf,mul_one,total]
  constructor
  · intro h
    have hs' : (∑ i, 2*(top H p i-1)) = ∑ i, collisions H i := by
      rw [he,collision_total hf hs]
      linarith
    exact fun i => (collision_exact hk i).mp
      ((sum_eq_sum_iff_of_le (s := univ) (fun i _ => collision_bound hk i)).mp hs' i (mem_univ i))
  · intro h
    have hs' := sum_congr (s₁ := univ) rfl fun i _ => (collision_exact hk i).mpr (h i)
    rw [he,collision_total hf hs] at hs'
    linarith

end
end PlanePack
