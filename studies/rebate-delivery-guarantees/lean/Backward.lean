import Facets

/-! Necessity of the two-rank recurrence for arbitrary anonymous rebates. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

variable {f : ℕ} {r : Bids}

theorem head_short (hs : 0 < s) (hk : s ≤ k)
    (h : s*t ≤ firstPaid s k (r k) (r (k+1))) : t ≤ r k := by
  rw [firstPaid,ite_eq_right (Nat.not_lt.mpr hk)] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast hs)

theorem head_forces (hk : k < s)
    (h : s*t ≤ firstPaid s k (r k) (r (k+1))) :
    k*(t-r k) ≤ ((s:ℝ)-k)*(r (k+1)-t) := by
  rw [firstPaid,ite_eq_left hk,total] at h
  linarith

theorem premium_bound (h : s*t ≤ firstPaid s k (r k) (r (k+1))) (hk : k < s)
    (hb : total n k (r k) (r (k+1)) ≤ n*t+b) :
    ((n:ℝ)-s)*(r (k+1)-t) ≤ b := by
  rw [firstPaid,ite_eq_left hk,total] at h
  unfold total at hb; linarith

theorem weak_rows (hs₀ : 0 < s) (hs : s ≤ n) (hk : k ≤ n) (hf : s < k+f)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (h : Weak n s k (n*t+b) (s*t) r) :
    Good n s k f t b (max 0 (t-r k)) := by
  by_cases htr : t ≤ r k
  · rw [max_eq_left (sub_nonpos.mpr htr)]
    exact zero_good hs ht hb
  induction f generalizing k with
  | zero =>
    have hh := head_short hs₀ (show s ≤ k by omega) (h.head k le_rfl hk)
    exact False.elim (htr hh)
  | succ f ih =>
    by_cases he : s ≤ k
    · exact False.elim (htr (head_short hs₀ he (h.head k le_rfl hk)))
    have hks : k < s := by omega
    have ht' := h.head k le_rfl hk
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge htr))]
    have h₁ := head_forces hks ht'
    have h₂ := premium_bound ht' hks (h.budget k le_rfl hk)
    have h₃ := h.budget (k+1) (by omega) (by omega)
    simp only [total,Nat.cast_add,Nat.cast_one] at h₃
    have hz : t-r k ≤ t := sub_le_self _ (h.nn k le_rfl hk)
    by_cases hlast : k+2 ≤ n
    · have hg : Good n s (k+2) f t b (max 0 (t-r (k+2))) := by
        by_cases hx : t ≤ r (k+2)
        · rw [max_eq_left (sub_nonpos.mpr hx)]
          exact zero_good hs ht hb
        · exact ih hlast (by omega) (h.later (by omega)) hx
      refine push hs hks hz h₁ h₂ ?_ hg
      have hu := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (t-r (k+2))) (remaining hs hks)
      linarith
    · have hn : (n:ℝ) = k+1 := by exact_mod_cast (show n = k+1 by omega)
      refine push hs hks hz h₁ h₂ ?_ (zero_good hs ht hb)
      rw [hn] at h₃ ⊢
      linarith

theorem necessary {F : Rule} (hm : m < n) (hs₀ : 0 < s) (hs : s ≤ n)
    (ht : 0 ≤ t) (h : Secure n m s 1 (s*t) F) :
    0 ≤ 1-n*t ∧ Good n s (m+1) (s+1) t (1-n*t) t := by
  have hw := weak_readout h hs
  have hb := sub_nonneg.mpr (hw.slack hm hs hs₀)
  have hw' : Weak n s (m+1) (n*t+(1-n*t)) (s*t) (Readout F) := by
    rw [add_sub_cancel]; exact hw
  have hr := weak_rows (f := s+1) hs₀ hs hm (by omega) ht hb hw'
  rw [readout_zero h hm,sub_zero,max_eq_right ht] at hr
  exact ⟨hb,hr⟩

end Rebate
