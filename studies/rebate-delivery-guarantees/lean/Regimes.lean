import Optimum

/-! Collapse, strict loss relative to perfectly equal payment, and
saturation of the first positive-price profile. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

theorem scarce (hm : m < n) (hs : s ≤ n) (hk : s ≤ m+1) :
    optimum n m s = 0 := by
  have hn : 0 < n := by omega
  have h := baseline_nn (k := m+1) hn hs
  have he := (terminal hk).mp (((baseline_iff hn hs h).mp le_rfl).2)
  rw [optimum,le_antisymm he h,mul_zero]

theorem baseline_pos (hk : k < s) (hs : s ≤ n) (hk₀ : 0 < k) : 0 < baseline n s k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hc : 0 < 1/(n:ℝ) := one_div_pos.mpr hn
  have hh : baseline n s k ∈ candidates n s k := min'_mem _ _
  rcases mem_insert.mp hh with hh|hh
  · exact hc.trans_eq hh.symm
  obtain ⟨l,hl,he⟩ := mem_image.mp hh
  rw [← he,Row.ceiling]
  split
  next hd =>
    apply div_pos _ hd
    rw [rows,ite_eq_left hk] at hl
    simp only [mem_insert,mem_image] at hl
    rcases hl with rfl|rfl|⟨l',hl',rfl⟩
    · simp [Row.denom] at hd
    · exact hp
    · obtain ⟨ha,hx,hy⟩ := rows_pos hs hl'
      have h₁ := remaining hs hk
      apply mul_pos hp
      rcases ha.eq_or_lt with he'|he'
      · by_contra! H
        have h₀ : ((n:ℝ)-k-1)*l'.y = 0 := by
          have hn' := mul_nonneg h₁ hy
          linarith
        have he₂ : (move n s k l').y = 0 := by
          simp only [move,← he',h₀,add_zero,mul_zero]
        have hm := (move_positive hs hk (rows_pos hs hl')).2.1
        have he₁ : (move n s k l').a = 0 := by simp [move,← he']
        rw [Row.denom,he₁,he₂] at hd
        linarith
      · exact add_pos_of_pos_of_nonneg he' (mul_nonneg h₁ hy)
  · exact hc

theorem positive_iff (hm : m < n) (hs : s ≤ n) :
    0 < optimum n m s ↔ m+1 < s := by
  constructor
  · intro h
    exact lt_of_not_ge fun hk => h.ne' (scarce hm hs hk)
  · intro hk
    exact mul_pos (by exact_mod_cast (show 0 < s by omega))
      (baseline_pos hk hs (Nat.succ_pos _))

theorem pure_row (n s k f : ℕ) (hk : 0 < k) :
    ∃ l ∈ rows n s k f, 0 < l.a ∧ l.x = 0 := by
  induction f generalizing k with
  | zero => exact ⟨⟨1,0,0⟩,by simp [rows],zero_lt_one,rfl⟩
  | succ f ih =>
    by_cases he : k < s
    · obtain ⟨l,hl,ha,hx⟩ := ih (k+2) (by omega)
      exact ⟨move n s k l,by rw [rows,ite_eq_left he]; simp only [mem_insert,mem_image]; exact .inr (.inr ⟨_,hl,rfl⟩),
        by simp only [move]; positivity, by simp [move,hx]⟩
    · exact ⟨⟨1,0,0⟩,by simp [rows,he],zero_lt_one,rfl⟩

theorem strict (m : ℕ) (hs : s ≤ n) (hs₀ : 0 < s) :
    optimum n m s < s/(n:ℝ) := by
  have hn : 0 < n := by omega
  have he := baseline_nn (k := m+1) hn hs
  have hu := (baseline_iff hn hs he).mp le_rfl
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : baseline n s (m+1) < 1/(n:ℝ) := by
    rw [lt_div_iff₀ hp]
    by_contra! hx
    have hb : 1-n*baseline n s (m+1) = 0 := by linarith [hu.1]
    obtain ⟨l,hl,ha,he'⟩ := pure_row n s (m+1) (s+1) (Nat.succ_pos _)
    have h₁ := hu.2 l hl
    have h₂ : 0 < baseline n s (m+1) := by
      apply lt_of_not_ge; intro hy
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hy]
    rw [Row.Holds,hb,he'] at h₁
    linarith [mul_pos ha h₂]
  rw [optimum,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left h (by exact_mod_cast hs₀)

theorem first_ceiling (hk : k < s) (hs : s ≤ n) (hk₀ : 0 < k) :
    s * baseline n s k ≤ ((s:ℝ)-k)/(n-k) := by
  have hn : 0 < n := by omega
  have h := baseline_nn (k := k) hn hs
  have he := ((active hk).mp ((baseline_iff hn hs h).mp le_rfl).2).2.1
  have hp : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  rw [le_div_iff₀ hp]
  linarith

/-- Sufficiently many lost deliveries make the first positive-price profile
binding. No count of possible losses is needed in the mechanism itself
beyond the stipulated guarantee. -/
theorem saturation (hk : k < s) (hs : s ≤ n) (hk₀ : 0 < k) (hd : k+1+s ≤ n) :
    s * baseline n s k = ((s:ℝ)-k)/(n-k) := by
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  have hu : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let t := ((s:ℝ)-k)/((n:ℝ)-k)/s
  let e := (k:ℝ)/((n:ℝ)-k)/s
  have ht : 0 ≤ t := by unfold t; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have heq : ((s:ℝ)-k)*e = k*t := by unfold t e; ring
  have hbudget : ((n:ℝ)-s)*e = 1-n*t := by
    unfold e t
    field_simp
    ring
  have hb : 0 ≤ 1-n*t := hbudget ▸ mul_nonneg (sub_nonneg.mpr
    (show (s:ℝ) ≤ n by exact_mod_cast hs)) he
  have hd' : (k:ℝ)+1+s ≤ n := by exact_mod_cast hd
  have hlow : (k+1)*e-(1-n*t) ≤ ((n:ℝ)-k-1)*0 := by
    linarith [mul_le_mul_of_nonneg_right hd' he]
  have hg : Good n s k (s+1) t (1-n*t) t :=
    push hs hk le_rfl heq.ge hbudget.le hlow (zero_good hs ht hb)
  have hbase := (baseline_iff hn hs ht).mpr ⟨hb,hg⟩
  exact le_antisymm (first_ceiling hk hs hk₀) ((div_le_iff₀' hs₀).mp hbase)

end Rebate
