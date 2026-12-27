import MassGrid

/-! Residual northwest completion, including prescribed lower quotas. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {P L : Grid n m}

def Balanced (a : Axis n → ℝ) (b : Axis m → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ (∑ i, a i) = ∑ j, b j

def Quota (a : Axis n → ℝ) (b : Axis m → ℝ) (L : Grid n m) : Prop :=
  (∀ i j, 0 ≤ L i j) ∧ (∀ i, rows L i ≤ a i) ∧ (∀ j, cols L j ≤ b j)

def upper (a : Axis n → ℝ) (b : Axis m → ℝ) (k l : ℕ) : ℝ := min (front a k) (front b l)

def north (a : Axis n → ℝ) (b : Axis m → ℝ) : Grid n m :=
  fun i j => (upper a b (i.val+1) (j.val+1) - upper a b i.val (j.val+1)) -
    (upper a b (i.val+1) j.val - upper a b i.val j.val)

theorem front_nonneg (ha : ∀ i, 0 ≤ a i) (k : ℕ) : 0 ≤ front a k :=
  sum_nonneg fun i _ => by split <;> [exact ha i; exact le_rfl]

theorem north_nonneg (h : Balanced a b) (i : Axis n) (j : Axis m) : 0 ≤ north a b i j := by
  have ha := h.1 i
  have hb := h.2.1 j
  unfold north upper
  rw [front_step, front_step]
  simp only [min_def]
  split_ifs <;> linarith

theorem cdf_north (h : Balanced a b) {k l : ℕ} (hk : k ≤ n+1) (hl : l ≤ m+1) :
    cdf (north a b) k l = upper a b k l := by
  have hin (i : Axis n) : front (north a b i) l =
      upper a b (i.val+1) l - upper a b i.val l := by
    rw [show north a b i = (fun j => (upper a b (i.val+1) (j.val+1) - upper a b i.val (j.val+1)) -
      (upper a b (i.val+1) j.val - upper a b i.val j.val)) from rfl]
    rw [front_diff (fun u => upper a b (i.val+1) u - upper a b i.val u) hl]
    simp [upper, front_zero, min_eq_right (front_nonneg h.1 _)]
  rw [cdf, funext hin, front_diff (fun u => upper a b u l) hk]
  simp [upper, front_zero, min_eq_left (front_nonneg h.2.1 _)]

theorem north_plan (h : Balanced a b) : Plan a b (north a b) := by
  refine ⟨north_nonneg h, front_ext ?_, front_ext ?_⟩
  · intro k hk
    have hle := front_le a a hk (fun _ => le_rfl) h.1
    rw [← cdf_rows, cdf_north h hk le_rfl, upper, front_full, ← h.2.2, ← front_full]
    exact min_eq_left hle
  · intro l hl
    have hle := front_le b b hl (fun _ => le_rfl) h.2.1
    rw [← cdf_cols, cdf_north h le_rfl hl, upper, front_full, h.2.2, ← front_full]
    exact min_eq_right hle

def fill (a : Axis n → ℝ) (b : Axis m → ℝ) (L : Grid n m) : Grid n m :=
  L + north (a - rows L) (b - cols L)

theorem residual_balance (h : Balanced a b) (hl : Quota a b L) :
    Balanced (a - rows L) (b - cols L) := by
  refine ⟨fun i => sub_nonneg.mpr (hl.2.1 i), fun j => sub_nonneg.mpr (hl.2.2 j), ?_⟩
  simp only [Pi.sub_apply, sum_sub_distrib, h.2.2, rows, cols]
  rw [sum_comm (f := L)]

theorem fill_plan (h : Balanced a b) (hl : Quota a b L) :
    Plan a b (fill a b L) ∧ L ≤ fill a b L := by
  obtain ⟨hn,hr,hc⟩ := north_plan (residual_balance h hl)
  refine ⟨⟨fun i j => add_nonneg (hl.1 i j) (hn i j), ?_, ?_⟩, ?_⟩
  · funext i
    have hi := congrFun hr i
    simp only [fill, rows, Pi.add_apply, Pi.sub_apply, sum_add_distrib] at hi ⊢
    linarith
  · funext j
    have hj := congrFun hc j
    simp only [fill, cols, Pi.add_apply, Pi.sub_apply, sum_add_distrib] at hj ⊢
    linarith
  · exact fun i j => le_add_of_nonneg_right (hn i j)

theorem residual_plan (hp : Plan a b P) (hl : L ≤ P) :
    Plan (a - rows L) (b - cols L) (P - L) := by
  refine ⟨fun i j => sub_nonneg.mpr (hl i j), ?_, ?_⟩
  · rw [← hp.2.1]
    funext i
    simp [rows, sum_sub_distrib]
  · rw [← hp.2.2]
    funext j
    simp [cols, sum_sub_distrib]

theorem fill_dominates (h : Balanced a b) (hl : Quota a b L)
    (hp : Plan a b P) (hle : L ≤ P) {k l : ℕ} (hk : k ≤ n+1) (hl' : l ≤ m+1) :
    cdf P k l ≤ cdf (fill a b L) k l := by
  have hmax := cdf_le (residual_plan hp hle) hk hl'
  rw [cdf_sub] at hmax
  rw [fill, cdf_add, cdf_north (residual_balance h hl) hk hl', upper]
  linarith

end Monge
