import Stability

/-! The first nontrivial survivor counts have an explicit change of regime.
Utility calculations refer to promised rebates, or to a fixed exogenous
delivery indicator for the recipient. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

theorem short_feasible (hk : k < s) (hs : s ≤ n) (hs' : s ≤ k+2)
    (ht : 0 ≤ t) (hb : 0 ≤ b) :
    Good n s k (s+1) t b t ↔
    max ((n:ℝ)-s) (k+1)*k*t ≤ ((s:ℝ)-k)*b := by
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  rw [max_mul_of_nonneg _ _ (show (0:ℝ) ≤ k by positivity),
    max_mul_of_nonneg _ _ ht,max_le_iff]
  constructor
  · intro h
    obtain ⟨e,w,_,he,_,hw,hw',hc,_⟩ := pull hs hk ht hb ht h
    have hz := le_antisymm ((terminal hs').mp hw') hw
    rw [hz,mul_zero] at hc
    exact ⟨((active hk).mp h).2.1,by
      linarith [mul_le_mul_of_nonneg_left hc hp.le,congrArg (fun a : ℝ => (k+1)*a) he]⟩
  · rintro ⟨ha,hb'⟩
    let e := k*t/((s:ℝ)-k)
    have he : ((s:ℝ)-k)*e = k*t := mul_div_cancel₀ _ hp.ne'
    refine push hs hk le_rfl he.ge ?_ ?_ (zero_good hs ht hb)
    · apply le_of_mul_le_mul_left _ hp
      linarith [congrArg (fun a : ℝ => ((n:ℝ)-s)*a) he]
    · apply le_of_mul_le_mul_left _ hp
      linarith [congrArg (fun a : ℝ => (k+1)*a) he]

def shortValue (n s k : ℕ) :=
  (s:ℝ)*((s:ℝ)-k)/(n*((s:ℝ)-k)+k*max ((n:ℝ)-s) (k+1))

theorem short_optimum (hk : k < s) (hs : s ≤ n) (hs' : s ≤ k+2) :
    s * baseline n s k = shortValue n s k := by
  have hn : 0 < n := by omega
  have hp : 0 < (s:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  let D := max ((n:ℝ)-s) (k+1)
  have hd : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let Z := (n:ℝ)*((s:ℝ)-k) + k*D
  have hz : 0 < Z := by unfold Z; positivity
  have ht := baseline_nn (k := k) hn hs
  have he (t : ℝ) (ht₀ : 0 ≤ t) :
      t ≤ baseline n s k ↔ t ≤ ((s:ℝ)-k)/Z := by
    rw [baseline_iff hn hs ht₀,le_div_iff₀ hz]
    constructor
    · rintro ⟨hb,hg⟩
      have hw := (short_feasible hk hs hs' ht₀ hb).mp hg
      unfold Z D; linarith
    · intro h
      have hb : 0 ≤ 1-n*t := by
        apply le_of_mul_le_mul_left _ hp
        unfold Z at h
        linarith [mul_nonneg ht₀ (mul_nonneg (show (0:ℝ) ≤ k by positivity) hd.le)]
      exact ⟨hb,(short_feasible hk hs hs' ht₀ hb).mpr (by unfold Z D at h; linarith)⟩
  have lhs := (he _ ht).mp le_rfl
  have rhs := (he _ (div_pos hp hz).le).mpr le_rfl
  rw [le_antisymm lhs rhs,shortValue,mul_div_assoc]

theorem five_bidders : optimum 5 1 4 = 1/2 := by
  rw [optimum,short_optimum (by decide) (by decide) (by decide)]
  norm_num [shortValue]

/-- One agent facing an opponents-only price, rebate and fixed tie rule. -/
def utility (value price rebate report : ℝ) (tie : Bool) :=
  rebate + if price < report ∨ (price = report ∧ tie) then value-price else 0

theorem incentive (value price rebate report : ℝ) (tie : Bool) :
    utility value price rebate report tie ≤ utility value price rebate value tie := by
  unfold utility
  split_ifs with h g k <;> try exact le_rfl
  · have he : value ≤ price := le_of_not_gt fun hh => g (.inl hh)
    linarith
  · rcases k with hg|⟨hg,_⟩ <;> linarith

theorem rational (value price rebate : ℝ) (tie : Bool) (h : 0 ≤ rebate) :
    0 ≤ utility value price rebate value tie := by
  unfold utility
  split
  next he => rcases he with he|⟨he,_⟩ <;> linarith
  · simpa

end Rebate
