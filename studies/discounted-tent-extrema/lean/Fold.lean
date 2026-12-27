import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local slack on the two branches of the symmetric tent map. -/

noncomputable section
namespace Tent

def UnitPt (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def fold (x : ℝ) : ℝ := min (2*x) (2-2*x)

def side (p : ℝ) : ℝ := if p ≤ 1/2 then -1 else 1

def loss (p x : ℝ) : ℝ := 2*side p*(p-x)+fold p-fold x

def clearance (p : ℝ) : ℝ := |1-2*p|

def buffer (p x : ℝ) : ℝ := min |p-x| (min p (1-p))

variable {p x : ℝ}

theorem fold_left (h : x ≤ 1/2) : fold x = 2*x :=
  min_eq_left (by linarith)

theorem fold_right (h : 1/2 ≤ x) : fold x = 2-2*x :=
  min_eq_right (by linarith)

theorem fold_unit (h : UnitPt x) : UnitPt (fold x) := by
  obtain ⟨a,b⟩ := h
  constructor
  · exact le_min (by linarith) (by linarith)
  rcases le_total x (1/2) with hl|hl
  · rw [fold_left hl]; linarith
  rw [fold_right hl]; linarith

theorem distance_max (hp : UnitPt p) (hx : UnitPt x) : |p-x| ≤ 1 := by
  obtain ⟨a,b⟩ := hp
  obtain ⟨c,d⟩ := hx
  rw [abs_le]
  constructor <;> linarith

theorem loss_low (h : p ≤ 1/2) : loss p x = 2*x-fold x := by
  simp only [loss,side,ite_eq_left h,fold_left h]
  ring

theorem loss_high (h : ¬ p ≤ 1/2) : loss p x = 2-2*x-fold x := by
  simp only [loss,side,ite_eq_right h,fold_right (le_of_not_ge h)]
  ring

theorem loss_range (p : ℝ) (hx : UnitPt x) : 0 ≤ loss p x ∧ loss p x ≤ 2 := by
  have ho := (fold_unit hx).1
  obtain ⟨h₁,h₂⟩ := hx
  by_cases h : p ≤ 1/2
  · rw [loss_low h]
    exact ⟨sub_nonneg.mpr (min_le_left _ _),by linarith⟩
  rw [loss_high h]
  exact ⟨sub_nonneg.mpr (min_le_right _ _),by linarith⟩

theorem same_branch (h : 2*|p-x| ≤ clearance p) : loss p x = 0 := by
  unfold clearance at h
  have hl := le_abs_self (p-x)
  have hr := neg_le_abs (p-x)
  by_cases hp : p ≤ 1/2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*p)] at h
    rw [loss_low hp,fold_left (by linarith : x ≤ 1/2),sub_self]
  rw [abs_of_nonpos (by linarith : 1-2*p ≤ 0)] at h
  rw [loss_high hp,fold_right (by linarith : 1/2 ≤ x),sub_self]

theorem fold_lip (p x : ℝ) : |fold p-fold x| ≤ 2*|p-x| := by
  have hl := le_abs_self (p-x)
  have hr := neg_le_abs (p-x)
  rw [abs_le]
  unfold fold
  rcases le_total (2*p) (2-2*p) with a|a <;> rcases le_total (2*x) (2-2*x) with b|b
  · rw [min_eq_left a,min_eq_left b]; constructor <;> linarith
  · rw [min_eq_left a,min_eq_right b]; constructor <;> linarith
  · rw [min_eq_right a,min_eq_left b]; constructor <;> linarith
  rw [min_eq_right a,min_eq_right b]; constructor <;> linarith

theorem distance_step (p : ℝ) (hx : UnitPt x) :
    2*|p-x| ≤ loss p x + |fold p-fold x| := by
  have h : |2*side p*(p-x)| = 2*|p-x| := by
    rw [abs_mul,abs_mul]
    unfold side
    split <;> norm_num
  rw [← h]
  have e : 2*side p*(p-x) = loss p x - (fold p-fold x) := by unfold loss; ring
  rw [e]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (loss_range p hx).1])

theorem free_distance (hx : UnitPt x) (h : loss p x = 0) :
    |fold p-fold x| = 2*|p-x| := by
  exact le_antisymm (fold_lip _ _) (by linarith [distance_step p hx])

theorem buffer_bounds (hp : UnitPt p) (x : ℝ) : 0 ≤ buffer p x ∧ buffer p x ≤ |p-x| :=
  ⟨le_min (abs_nonneg _) (le_min hp.1 (sub_nonneg.mpr hp.2)),min_le_left _ _⟩

theorem buffer_lip (p x : ℝ) : buffer (fold p) (fold x) ≤ 2*buffer p x := by
  have h₀ : buffer (fold p) (fold x) ≤ |fold p-fold x| := min_le_left _ _
  have h₁ : buffer (fold p) (fold x) ≤ fold p := (min_le_right _ _).trans (min_le_left _ _)
  change buffer (fold p) (fold x) ≤ 2*min |p-x| (min p (1-p))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min (h₀.trans (fold_lip _ _)) (le_min (h₁.trans (min_le_left _ _)) ?_)
  exact h₁.trans ((min_le_right _ _).trans_eq (by ring))

theorem charge (h : |p-x| ≤ 1/4) :
    loss p x + 2*buffer (fold p) (fold x) ≤ 4*buffer p x := by
  by_cases he : 2*|p-x| ≤ clearance p
  · rw [same_branch he]; linarith [buffer_lip p x]
  have ha := le_abs_self (1-2*p)
  have hb := neg_le_abs (1-2*p)
  unfold clearance at he
  have hc : buffer p x = |p-x| := min_eq_left (le_min (by linarith) (by linarith))
  rw [hc]
  have hd : buffer (fold p) (fold x) ≤ 1-fold p :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hl := le_abs_self (p-x)
  have hr := neg_le_abs (p-x)
  by_cases hp : p ≤ 1/2
  · rw [loss_low hp]
    rcases le_total x (1/2) with hx|hx
    · linarith [fold_left hx,buffer_lip p x]
    linarith [fold_left hp,fold_right hx]
  rw [loss_high hp]
  rcases le_total x (1/2) with hx|hx
  · linarith [fold_right (le_of_not_ge hp),fold_left hx]
  linarith [fold_right hx,buffer_lip p x]

end Tent
