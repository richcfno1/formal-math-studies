import Curvature

/-! Exact penalties for lower quotas, measured relative to the unrestricted optimum. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {L P C : Grid n m}

def levels (a : Axis n → ℝ) (i : Fin n) := front a (i.val+1)
def skew (a : Axis n → ℝ) (b : Axis m → ℝ) (x : Cut n m) := levels a x.1 - levels b x.2

def fee (a : Axis n → ℝ) (b : Axis m → ℝ) (L : Grid n m) (x : Cut n m) : ℝ :=
  min (levels a x.1) (levels b x.2) - rect L x -
  min (levels a x.1 - levels (rows L) x.1) (levels b x.2 - levels (cols L) x.2)

def penalty (a : Axis n → ℝ) (b : Axis m → ℝ) (w : Cut n m → ℝ) (L : Grid n m) : ℝ :=
  ∑ x, w x * fee a b L x

def Optimal (a : Axis n → ℝ) (b : Axis m → ℝ) (C P : Grid n m) : Prop :=
  Plan a b P ∧ ∀ Q, Plan a b Q → cost C P ≤ cost C Q

theorem north_optimal (h : Balanced a b) (hc : IsMonge C) : Optimal a b C (north a b) := by
  refine ⟨north_plan h, fun Q hq => sub_nonneg.mp ?_⟩
  rw [cost_gap C hq (north_plan h)]
  apply sum_nonneg
  intro x _
  apply mul_nonneg (hc x) (sub_nonneg.mpr ?_)
  unfold rect
  rw [cdf_north h (by omega) (by omega)]
  exact cdf_le hq (by omega) (by omega)

theorem optimal_iff (h : Balanced a b) (hc : IsMonge C) (hp : Plan a b P) :
    Optimal a b C P ↔ cost C P = cost C (north a b) := by
  have hn := north_optimal h hc
  exact ⟨fun ho => le_antisymm (ho.2 _ hn.1) (hn.2 _ hp),
    fun he => ⟨hp, fun Q hq => he.trans_le (hn.2 Q hq)⟩⟩

theorem fee_eq (h : Balanced a b) (hl : Quota a b L) (x : Cut n m) :
    fee a b L x = rect (north a b) x - rect (fill a b L) x := by
  unfold fee levels rect fill
  rw [cdf_add, cdf_north h (by omega) (by omega),
      cdf_north (residual_balance h hl) (by omega) (by omega)]
  unfold upper
  rw [front_sub, front_sub]
  ring

theorem fee_nonneg (h : Balanced a b) (hl : Quota a b L) (x : Cut n m) :
    0 ≤ fee a b L x := by
  rw [fee_eq h hl, sub_nonneg, rect, rect, cdf_north h (by omega) (by omega)]
  exact cdf_le (fill_plan h hl).1 (by omega) (by omega)

theorem fill_loss (h : Balanced a b) (hl : Quota a b L) (C : Grid n m) :
    cost C (fill a b L) - cost C (north a b) = penalty a b (bend C) L := by
  rw [cost_gap C (fill_plan h hl).1 (north_plan h)]
  simp only [penalty, fee_eq h hl]

theorem fill_min (h : Balanced a b) (hl : Quota a b L) (hc : IsMonge C)
    (hp : Plan a b P) (hle : L ≤ P) : cost C (fill a b L) ≤ cost C P := by
  apply sub_nonneg.mp
  rw [cost_gap C hp (fill_plan h hl).1]
  exact sum_nonneg fun x _ =>
    mul_nonneg (hc x) (sub_nonneg.mpr (fill_dominates h hl hp hle
      (show x.1.val+1 ≤ n+1 by omega) (show x.2.val+1 ≤ m+1 by omega)))

theorem penalty_exact (h : Balanced a b) (hl : Quota a b L) (hc : IsMonge C) :
    IsLeast {z | ∃ P, Plan a b P ∧ L ≤ P ∧ cost C P - cost C (north a b) = z}
      (penalty a b (bend C) L) := by
  obtain ⟨hp,hle⟩ := fill_plan h hl
  refine ⟨⟨_, hp, hle, fill_loss h hl C⟩, ?_⟩
  rintro z ⟨Q,hq,hL,rfl⟩
  rw [← fill_loss h hl]
  linarith [fill_min h hl hc hq hL]

theorem free_quotas (h : Balanced a b) (hl : Quota a b L) (hc : IsMonge C) :
    (∃ P, Optimal a b C P ∧ L ≤ P) ↔
    ∀ x, 0 < bend C x → fee a b L x = 0 := by
  obtain ⟨hp,hL⟩ := fill_plan h hl
  have hn : ∀ x ∈ (univ : Finset (Cut n m)), 0 ≤ bend C x * fee a b L x :=
    fun x _ => mul_nonneg (hc x) (fee_nonneg h hl x)
  constructor
  · rintro ⟨P,ho,hle⟩ x hx
    have he : cost C (fill a b L) = cost C (north a b) :=
      le_antisymm ((fill_min h hl hc ho.1 hle).trans (ho.2 _ (north_plan h)))
        ((north_optimal h hc).2 _ hp)
    have hs : penalty a b (bend C) L = 0 := by rw [← fill_loss h hl, he, sub_self]
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hs x (mem_univ x))).resolve_left hx.ne'
  · intro hall
    refine ⟨_, (optimal_iff h hc hp).mpr (sub_eq_zero.mp ?_), hL⟩
    rw [fill_loss h hl, penalty]
    apply sum_eq_zero
    intro x _
    rcases (hc x).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · rw [hall x he, mul_zero]

end Monge
