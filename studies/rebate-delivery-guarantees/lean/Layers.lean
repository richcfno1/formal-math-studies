import Ranks

/-! Extending step profiles to arbitrary ranked real bids. The extension is
linear in the opponents' bids, although the upper bound assumes no linearity. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

def price (v : Bids) (j : ℕ) := v j - v (j+1)

def extend (n : ℕ) (r : Bids) (v : Bids) := ∑ j ∈ range n, v j * (r (j+2)-r (j+1))

def blockAmount (r : Bids) (k : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, block k (r k) (r (k+1)) i

theorem layers {v : Bids} (hv : Ranked n v) (i : ℕ) :
    v i = ∑ j ∈ range n, price v j * step (j+1) i := by
  let w (j : ℕ) := v (max i j)
  have hz : w n = 0 := le_antisymm ((hv.1 (le_max_right i n)).trans_eq hv.2.2) (hv.2.1 _)
  have h : v i = ∑ j ∈ range n, (w j - w (j+1)) := by
    rw [sum_range_sub',hz,sub_zero]
    simp [w]
  refine h.trans (sum_congr rfl fun j _ => ?_)
  by_cases he : i < j+1
  · simp [w,price,step,he,max_eq_right (Nat.le_of_lt_succ he),max_eq_right he.le]
  · simp [w,price,step,he,max_eq_left (show j ≤ i by omega),max_eq_left (show j+1 ≤ i by omega)]

theorem extension_step (r : Bids) (h : r 1 = 0) (hk : k ≤ n) :
    extend n r (step k) = r (k+1) := by
  have hf : (range n).filter (fun i => i < k) = range k := by
    ext i; simp only [mem_filter,mem_range]; omega
  unfold extend step
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,hf]
  rw [sum_range_sub (fun j => r (j+1)),h,sub_zero]

theorem extension_issue (r : Bids) (h : r 1 = 0) (hk : k ≤ n) (i : ℕ) :
    issue (extend n r) (step k) i = block k (r k) (r (k+1)) i := by
  rw [issue,erase_step,block]
  split
  next hi =>
    rw [extension_step r h (show k-1 ≤ n by omega),Nat.sub_add_cancel (show 1 ≤ k by omega)]
  · exact extension_step r h hk

theorem issue_layers {v : Bids} (hv : Ranked n v) (r : Bids) (h : r 1 = 0) (i : ℕ) :
    issue (extend n r) v i =
      ∑ j ∈ range n, price v j * block (j+1) (r (j+1)) (r (j+2)) i := by
  have he (k : ℕ) : eraseBid v i k =
      ∑ j ∈ range n, price v j * eraseBid (step (j+1)) i k := layers hv _
  calc
    _ = ∑ j ∈ range n, price v j * issue (extend n r) (step (j+1)) i := by
      unfold issue extend
      simp only [he,mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _ = _ := sum_congr rfl fun j hj => by rw [extension_issue r h (mem_range.mp hj)]

theorem amount_layers {v : Bids} (hv : Ranked n v) (r : Bids) (h : r 1 = 0) (S : Finset ℕ) :
    amount (extend n r) v S =
      ∑ j ∈ range n, price v j * blockAmount r (j+1) S := by
  simp only [amount,issue_layers hv r h,blockAmount,mul_sum]
  exact sum_comm

structure Stage (n s : ℕ) (B T : ℝ) (r : Bids) (k : ℕ) : Prop where
  nn : 0 ≤ r k
  next : 0 ≤ r (k+1)
  budget : total n k (r k) (r (k+1)) ≤ B
  kept : ∀ S, Survives n s S → T ≤ blockAmount r k S

def Schedule (n s k : ℕ) (B T : ℝ) (r : Bids) :=
  ∀ j, k ≤ j → j ≤ n → Stage n s B T r j

variable {B T : ℝ} {r : Bids}

theorem dormant (hr : ∀ i ≤ m+1, r i = 0) (hk : k ≤ m) :
    Stage n s 0 0 r k := by
  have h₀ := hr k (by omega)
  have h₁ := hr (k+1) (by omega)
  constructor
  · exact h₀.ge
  · exact h₁.ge
  · simp [total,h₀,h₁]
  · intro S _; simp [blockAmount,h₀,h₁,block]

theorem stage_all (hr : ∀ i ≤ m+1, r i = 0) (hc : Schedule n s (m+1) B T r)
    (k : ℕ) (hk : k ≤ n) : Stage n s (B*step k m) (T*step k m) r k := by
  by_cases he : m < k
  · simpa [step,he] using hc k he hk
  · simpa [step,he] using (dormant (n := n) (s := s) hr (le_of_not_gt he))

theorem extend_secure (hr : ∀ i ≤ m+1, r i = 0) (hc : Schedule n s (m+1) B T r) :
    Secure n m s B T (extend n r) := by
  have h₀ := hr 1 (by omega)
  constructor
  · intro v hv i _
    rw [issue_layers hv r h₀]
    refine sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr (hv.1 (Nat.le_succ j))) ?_
    have h := stage_all hr hc (j+1) (mem_range.mp hj)
    unfold block; split
    · exact h.nn
    · exact h.next
  · intro v hv
    rw [amount_layers hv r h₀,layers hv m,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h := stage_all hr hc (j+1) (mem_range.mp hj)
    rw [blockAmount,sum_block (show j+1 ≤ n from mem_range.mp hj),mul_left_comm B]
    exact mul_le_mul_of_nonneg_left h.budget (sub_nonneg.mpr (hv.1 (Nat.le_succ j)))
  · intro v hv S hs
    rw [amount_layers hv r h₀,layers hv m,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h := stage_all hr hc (j+1) (mem_range.mp hj)
    rw [mul_left_comm T]
    exact mul_le_mul_of_nonneg_left (h.kept S hs) (sub_nonneg.mpr (hv.1 (Nat.le_succ j)))

end Rebate
