import Forward

/-! Explicit finite minimization. Every row gives one ratio after
substituting b = 1 - n t. Nonpositive denominators give no restriction. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

def Row.denom (l : Row) (n : ℕ) := l.a-l.x+n*l.y

def Row.ceiling (l : Row) (n : ℕ) :=
  if 0 < l.denom n then l.y / l.denom n else 1 / (n:ℝ)

abbrev candidates (n s k : ℕ) :=
  insert (1/(n:ℝ)) ((rows n s k (s+1)).image fun l => l.ceiling n)

def baseline (n s k : ℕ) := (candidates n s k).min' (insert_nonempty _ _)

def optimum (n m s : ℕ) := s * baseline n s (m+1)

variable {l : Row} {F : Rule} {T : ℝ}

theorem row_iff (h : l.Positive) (ht : 0 ≤ t) (hu : t ≤ 1/(n:ℝ)) :
    l.Holds t (1-n*t) t ↔ t ≤ l.ceiling n := by
  rw [Row.Holds,Row.ceiling]
  split
  next hp =>
    rw [le_div_iff₀ hp,Row.denom]; constructor <;> intro <;> linarith
  next hp =>
    have he := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)
    unfold Row.denom at he
    exact iff_of_true (by linarith [h.2.2]) hu

theorem baseline_iff (hn : 0 < n) (hs : s ≤ n) (ht : 0 ≤ t) :
    t ≤ baseline n s k ↔ 0 ≤ 1-n*t ∧ Good n s k (s+1) t (1-n*t) t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu : t ≤ 1/(n:ℝ) ↔ 0 ≤ 1-n*t := by
    rw [le_div_iff₀ hp,sub_nonneg,mul_comm]
  rw [baseline,le_min'_iff]
  simp only [candidates,forall_mem_insert,forall_mem_image]
  constructor
  · rintro ⟨hh,h⟩
    exact ⟨hu.mp hh,fun l hl => (row_iff (rows_pos hs hl) ht hh).mpr (h hl)⟩
  · rintro ⟨hh,h⟩
    exact ⟨hu.mpr hh,fun {_} hl => (row_iff (rows_pos hs hl) ht (hu.mpr hh)).mp (h _ hl)⟩

theorem baseline_nn (hn : 0 < n) (hs : s ≤ n) : 0 ≤ baseline n s k := by
  rw [baseline_iff hn hs le_rfl]
  have hb : (0:ℝ) ≤ 1-n*0 := by simp
  exact ⟨hb,zero_good hs le_rfl hb⟩

theorem attainable (hm : m < n) (hs : s ≤ n) :
    ∃ r, Secure n m s 1 (optimum n m s) (extend n r) := by
  have hn : 0 < n := by omega
  have ht := baseline_nn (k := m+1) hn hs
  obtain ⟨hb,hg⟩ := (baseline_iff hn hs ht).mp le_rfl
  exact sufficient hs ht hb hg

theorem exact_iff (hm : m < n) (hs₀ : 0 < s) (hs : s ≤ n) (hT : 0 ≤ T) :
    (∃ F, Secure n m s 1 T F) ↔ T ≤ optimum n m s := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs₀
  have ht := div_nonneg hT hp.le
  rw [optimum,← div_le_iff₀' hp,baseline_iff (by omega) hs ht]
  constructor
  · rintro ⟨F,h⟩
    exact necessary hm hs₀ hs ht (by rw [mul_div_cancel₀ _ hp.ne']; exact h)
  · rintro ⟨hb,hg⟩
    obtain ⟨r,hr⟩ := sufficient hs ht hb hg
    rw [mul_div_cancel₀ _ hp.ne'] at hr
    exact ⟨_,hr⟩

theorem survives_zero (n m : ℕ) : optimum n m 0 = 0 := by simp [optimum]

theorem no_survival (h : Secure n m 0 1 T F) (hm : m < n) : T ≤ 0 := by
  have e := h.paid _ (ranked_step hm) _ (head_survives (Nat.zero_le _))
  simpa [step,amount] using e

theorem complete (hm : m < n) (hs : s ≤ n) (hT : 0 ≤ T) :
    (∃ F, Secure n m s 1 T F) ↔ T ≤ optimum n m s := by
  by_cases h : s = 0
  · subst s
    rw [survives_zero n m]
    constructor
    · rintro ⟨_,hx⟩; exact no_survival hx hm
    · intro hx
      obtain ⟨r,hr⟩ := attainable hm (Nat.zero_le n)
      rw [le_antisymm hx hT]
      exact ⟨_,by rwa [survives_zero n m] at hr⟩
  exact exact_iff hm (Nat.pos_of_ne_zero h) hs hT

end Rebate
