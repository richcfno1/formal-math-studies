import Layers

/-! A single adversarial choice suffices in the necessity direction.
At every binary profile only the s highest ranks receive payment. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

structure Weak (n s k : ℕ) (B T : ℝ) (r : Bids) : Prop where
  nn : ∀ j, k ≤ j → j ≤ n → 0 ≤ r j
  budget : ∀ j, k ≤ j → j ≤ n → total n j (r j) (r (j+1)) ≤ B
  head : ∀ j, k ≤ j → j ≤ n → T ≤ firstPaid s j (r j) (r (j+1))

variable {B T : ℝ} {r : Bids} {F : Rule}

theorem readout_nn (h : Secure n m s B T F) (hk : 0 < k) (hn : k ≤ n) :
    0 ≤ Readout F k := by
  have he := h.nn (step k) (ranked_step hn) 0 (hk.trans_le hn)
  simpa [issue_step,block,hk] using he

theorem readout_zero (h : Secure n m s B T F) (hm : m < n) :
    Readout F (m+1) = 0 := by
  have hb := h.budget _ (ranked_step hm.le)
  rw [spend_step _ hm.le,step,ite_eq_right (lt_irrefl m),mul_zero,total] at hb
  have hx : 0 ≤ (m : ℝ)*Readout F m := by
    by_cases he : m = 0
    · simp [he]
    · exact mul_nonneg (by positivity) (readout_nn h (Nat.pos_of_ne_zero he) hm.le)
  have hg : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hg)
    (readout_nn h (Nat.succ_pos _) hm)

theorem weak_readout (h : Secure n m s B T F) (hs : s ≤ n) :
    Weak n s (m+1) B T (Readout F) := by
  refine ⟨fun j hj hn => readout_nn h (by omega) hn,?_,?_⟩
  · intro j hj hn
    have he := h.budget _ (ranked_step hn)
    rwa [spend_step _ hn,step,ite_eq_left (show m < j from hj),mul_one] at he
  · intro j hj hn
    have he := h.paid _ (ranked_step hn) _ (head_survives hs)
    rwa [receive_step,step,ite_eq_left (show m < j from hj),mul_one] at he

theorem Weak.later (h : Weak n s k B T r) {j : ℕ} (hj : k ≤ j) : Weak n s j B T r :=
  ⟨fun _ hi => h.nn _ (hj.trans hi),fun _ hi => h.budget _ (hj.trans hi),
    fun _ hi => h.head _ (hj.trans hi)⟩

theorem Weak.slack (h : Weak n s k B ((s:ℝ)*t) r) (hk : k ≤ n) (hs : s ≤ n)
    (hs₀ : 0 < s) : n*t ≤ B := by
  have hh := h.head n hk le_rfl
  have hb := h.budget n hk le_rfl
  rw [firstPaid,ite_eq_right (Nat.not_lt.mpr hs)] at hh
  have ht := le_of_mul_le_mul_left hh (show (0:ℝ) < s by exact_mod_cast hs₀)
  rw [total,sub_self,zero_mul,add_zero] at hb
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hb

theorem max_loss {S : Finset ℕ} (hs : Survives n s S) (hk : k ≤ n)
    (x y z : ℝ) (hx : x ≤ z) (hy : y ≤ z) :
    total n k x y - ((n:ℝ)-s)*z ≤ ∑ i ∈ S, block k x y i := by
  have hh := sum_sdiff (f := block k x y) hs.1
  rw [sum_block hk] at hh
  have h₁ := sum_le_card_nsmul (range n \ S) (block k x y) z (by
    intro i _; unfold block; split <;> assumption)
  have hsn : s ≤ n := by simpa [hs.2] using card_le_card hs.1
  rw [card_sdiff_of_subset hs.1,card_range,hs.2,nsmul_eq_mul,Nat.cast_sub hsn] at h₁
  linarith

theorem floor_paid {S : Finset ℕ} (hs : Survives n s S) (k : ℕ)
    {x y : ℝ} (hx : t ≤ x) (hy : t ≤ y) :
    s*t ≤ ∑ i ∈ S, block k x y i := by
  have h : ∑ _i ∈ S, t = s*t := by rw [sum_const,hs.2,nsmul_eq_mul]
  exact h.symm.trans_le (sum_le_sum fun i _ => by unfold block; split <;> assumption)

end Rebate
