import Obligations

/-! Work at target s t and budget n t + b. A deficit z in the current
rebate is limited by homogeneous rows a z ≤ x t + y b. Eliminating two
successive positions sends each later row to exactly one earlier row. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

structure Row where
  a : ℝ
  x : ℝ
  y : ℝ

noncomputable instance rowEq : DecidableEq Row := Classical.decEq _

def Row.Holds (l : Row) (t b z : ℝ) := l.a*z ≤ l.x*t + l.y*b
def Row.Positive (l : Row) := 0 ≤ l.a ∧ 0 ≤ l.x ∧ 0 ≤ l.y

def boundRow (n s k : ℕ) : Row :=
  ⟨((n:ℝ)-s)*k,0,(s:ℝ)-k⟩

def move (n s k : ℕ) (l : Row) : Row :=
  ⟨(k:ℝ)*(k+1)*l.a,((s:ℝ)-k)*(n-k-1)*l.x,
   ((s:ℝ)-k)*(l.a+(n-k-1)*l.y)⟩

def rows (n s : ℕ) : ℕ → ℕ → Finset Row
  | _,0 => {⟨1,0,0⟩}
  | k,f+1 => if k < s then
      insert ⟨1,1,0⟩ (insert (boundRow n s k) ((rows n s (k+2) f).image (move n s k)))
    else {⟨1,0,0⟩}

def Good (n s k f : ℕ) (t b z : ℝ) := ∀ l ∈ rows n s k f, l.Holds t b z

variable {f : ℕ} {z w e : ℝ} {l : Row}

theorem move_positive (hs : s ≤ n) (hk : k < s) (h : l.Positive) :
    (move n s k l).Positive := by
  have ha : 0 ≤ (s:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have h₁ : 0 ≤ (n:ℝ)-k-1 := by
    have hc : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
    linarith
  obtain ⟨_,_,_⟩ := h
  unfold Row.Positive move
  dsimp
  exact ⟨by positivity,by positivity,by positivity⟩

theorem rows_pos (hs : s ≤ n) (h : l ∈ rows n s k f) : l.Positive := by
  induction f generalizing l k with
  | zero =>
    simp only [rows,mem_singleton] at h
    subst l; norm_num [Row.Positive]
  | succ f ih =>
    rw [rows] at h
    split at h
    next hk =>
      simp only [mem_insert,mem_image] at h
      rcases h with rfl|rfl|⟨r,hr,rfl⟩
      · norm_num [Row.Positive]
      · have ha : 0 ≤ (n:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hs)
        have hb : 0 ≤ (s:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk.le)
        exact ⟨mul_nonneg ha (by positivity),le_rfl,hb⟩
      · exact move_positive hs hk (ih hr)
    next =>
      rw [mem_singleton] at h
      subst l; norm_num [Row.Positive]

theorem zero_good (hs : s ≤ n) (ht : 0 ≤ t) (hb : 0 ≤ b) : Good n s k f t b 0 := by
  intro l hl
  obtain ⟨_,hx,hy⟩ := rows_pos hs hl
  rw [Row.Holds,mul_zero]; exact add_nonneg (mul_nonneg hx ht) (mul_nonneg hy hb)

theorem terminal (hk : s ≤ k) : Good n s k f t b z ↔ z ≤ 0 := by
  cases f <;> simp [Good,rows,Row.Holds,Nat.not_lt.mpr hk]

theorem active (hk : k < s) :
    Good n s k (f+1) t b z ↔ z ≤ t ∧ ((n:ℝ)-s)*k*z ≤ ((s:ℝ)-k)*b ∧
      ∀ l ∈ rows n s (k+2) f, (move n s k l).Holds t b z := by
  simp [Good,rows,hk,boundRow,Row.Holds]

theorem good_le (ht : 0 ≤ t) (h : Good n s k f t b z) : z ≤ t := by
  cases f with
  | zero =>
    simp [Good,rows,Row.Holds] at h; exact h.trans ht
  | succ f =>
    rcases lt_or_ge k s with hk|hk
    · exact ((active hk).mp h).1
    · exact ((terminal hk).mp h).trans ht

theorem move_iff (hk : k < s) (he : ((s:ℝ)-k)*e = k*z) :
    (move n s k l).Holds t b z ↔
    l.a*((k+1)*e-b) ≤ ((n:ℝ)-k-1)*(l.x*t+l.y*b) := by
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  rw [← mul_le_mul_iff_right₀ hp]
  simp only [Row.Holds,move]
  have hm := congrArg (fun u : ℝ => (k+1)*l.a*u) he
  constructor <;> intro <;> linarith

theorem remaining (hs : s ≤ n) (hk : k < s) : 0 ≤ (n:ℝ)-k-1 := by
  have hc : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
  linarith

theorem one_positive (n s k f : ℕ) : ∃ l ∈ rows n s k f, 0 < l.a := by
  cases f with
  | zero => exact ⟨⟨1,0,0⟩,by simp [rows],zero_lt_one⟩
  | succ f =>
    rcases lt_or_ge k s with hk|hk
    · exact ⟨⟨1,1,0⟩,by simp [rows,hk],zero_lt_one⟩
    · exact ⟨⟨1,0,0⟩,by simp [rows,Nat.not_lt.mpr hk],zero_lt_one⟩

/-- Any legal pair of successive compensations implies all earlier constraints.
Slack in either rank is allowed. -/
theorem push (hs : s ≤ n) (hk : k < s) (hz : z ≤ t)
    (he : k*z ≤ ((s:ℝ)-k)*e) (hb : ((n:ℝ)-s)*e ≤ b)
    (hw : (k+1)*e-b ≤ ((n:ℝ)-k-1)*w)
    (hg : Good n s (k+2) f t b w) : Good n s k (f+1) t b z := by
  have hn : 0 ≤ (n:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hs)
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  refine (active hk).mpr ⟨hz,?_,fun l hl => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_left hb hp.le]
  have ha := (rows_pos hs hl).1
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((k:ℝ)+1)*l.a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le ha)
  have h₃ := mul_le_mul_of_nonneg_left (show l.a*w ≤ l.x*t+l.y*b from hg l hl)
    (mul_nonneg hp.le (remaining hs hk))
  simp only [Row.Holds,move]
  linarith only [h₁,h₂,h₃]

/-- The reverse construction takes the smallest nonnegative next deficit.
A terminal pair with no bidders below it needs no division. -/
theorem pull (hs : s ≤ n) (hk : k < s) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hg : Good n s k (f+1) t b z) :
    ∃ e w : ℝ, 0 ≤ e ∧ ((s:ℝ)-k)*e = k*z ∧ ((n:ℝ)-s)*e ≤ b ∧
      0 ≤ w ∧ Good n s (k+2) f t b w ∧ (k+1)*e-b ≤ ((n:ℝ)-k-1)*w ∧
      (w = 0 ∨ (k+1)*e-b = ((n:ℝ)-k-1)*w) := by
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  let e := k*z/((s:ℝ)-k)
  have he : ((s:ℝ)-k)*e = k*z := mul_div_cancel₀ _ hp.ne'
  obtain ⟨_,hu,hm⟩ := (active hk).mp hg
  have h₁ : ((n:ℝ)-s)*e ≤ b := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith [congrArg (fun t : ℝ => ((n:ℝ)-s)*t) he]
  have h₂ : ∀ l ∈ rows n s (k+2) f,
      l.a*((k+1)*e-b) ≤ ((n:ℝ)-k-1)*(l.x*t+l.y*b) :=
    fun l hl => (move_iff hk he).mp (hm l hl)
  have h₀ : 0 ≤ e := div_nonneg (mul_nonneg (by positivity) hz) hp.le
  by_cases hz' : (k+1)*e-b ≤ 0
  · exact ⟨e,0,h₀,he,h₁,le_rfl,zero_good hs ht hb,by rw [mul_zero]; exact hz',.inl rfl⟩
  have hc : 0 < (n:ℝ)-k-1 := by
    rcases (remaining hs hk).eq_or_lt with hr|hr
    · obtain ⟨l,hl,ha⟩ := one_positive n s (k+2) f
      have h₃ := h₂ l hl
      rw [← hr,zero_mul] at h₃
      exact False.elim ((mul_pos ha (lt_of_not_ge hz')).not_ge h₃)
    · exact hr
  let w := ((k+1)*e-b)/((n:ℝ)-k-1)
  have hw : (k+1)*e-b = ((n:ℝ)-k-1)*w := (mul_div_cancel₀ _ hc.ne').symm
  refine ⟨e,w,h₀,he,h₁,(div_pos (lt_of_not_ge hz') hc).le,?_,hw.le,.inr hw⟩
  intro l hl
  have h₃ := h₂ l hl
  rw [hw,mul_left_comm] at h₃
  exact le_of_mul_le_mul_left h₃ hc

end Rebate
