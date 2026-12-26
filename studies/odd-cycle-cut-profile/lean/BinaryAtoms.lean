import Segment

/-!
# Minimum number of atoms with binary joins

A six-vertex graph would still be complete between its consecutive
classes. Hence lowering the actual minimum degree while keeping a high
distance requires two extra atoms at once.
-/

namespace OddCut

noncomputable section

def BinaryAt (d r : ℝ) (n : ℕ) : Prop :=
  ∃ (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ), Binary A ∧ Fixed w A d r

def binarySize (d r : ℝ) : ℕ := if r ≤ cap d then 5 else 7

variable {d r : ℝ}

theorem binary_minimum (ht : 3 < 8*d) (hr : Region d r) :
    BinaryAt d r (binarySize d r) ∧ ∀ n, BinaryAt d r n → binarySize d r ≤ n := by
  unfold binarySize
  by_cases he : r ≤ cap d
  · rw [ite_eq_left he]
    obtain ⟨w,hw⟩ := five_realize ht hr.1 hr.2.1 he
    refine ⟨⟨w,full id,full_binary _,hw⟩, ?_⟩
    rintro n ⟨w',A,_,h⟩
    simpa using at_least_five h.1 ht
  · rw [ite_eq_right he]
    have hl (n) (h : BinaryAt d r n) : 7 ≤ n := by
      obtain ⟨w,A,hb,hf⟩ := h
      by_contra! hn
      exact he (six_cap hf ht hb (by rw [Fintype.card_fin];omega))
    obtain ⟨n,hn,h⟩ := realize ht hr
    have heq : n = 7 := by have := hl n h; omega
    exact ⟨heq ▸ h,hl⟩

theorem strict_binary_gap (hd : 3 < 8*d) (hu : 5*d < 2) : cap d < 1/25 := by
  unfold cap
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 3-5*d by linarith)]

/-- The complete-join cap is attained, with all other entries strictly
determined up to the cyclic labeling at the first degree minimum. -/
theorem binary_boundary (hd : 3 < 8*d) (hu : 5*d ≤ 2) :
    BinaryAt d (cap d) 5 ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        n ≤ 6 → Binary A → Fixed w A d (cap d) →
        ∃ a i, Function.Surjective a ∧ A = full a ∧ size w a = crown d i := by
  have h0 : 0 < low d := by unfold low;linarith
  have hs : 0 ≤ span d := by unfold span; linarith
  have hb := segment_fixed h0 hs le_rfl
  rw [show value d (span d) = cap d by unfold value low span cap;ring] at hb
  refine ⟨⟨_,_,full_binary _,hb⟩, ?_⟩
  rintro n w A hn hbin ⟨hf,he,x,hx⟩
  obtain ⟨a,ha⟩ := extend hf hd
  obtain rfl := small_full ha h0 hbin (by simpa)
  exact ⟨a,a x,ha.onto,rfl,(complete_cap ha h0 x hx).2 he⟩

end
end OddCut
