import Law

open Finset
namespace Clusteron
noncomputable section

variable {K : Type} [Field K]

structure Resolvent (w : ℤ → K) : Prop where
  nz : ∀ a, w a ≠ 0
  diff : ∀ a b, w a - w b = ((b : K)-a)*w a*w b

def potential (w : ℤ → K) (n : ℕ) (h : State) := ∏ i ∈ range n, w (h i)

def kernel (w : ℤ → K) (n : ℕ) (d : ℤ) (r : ℕ) := w d ^ r * w (d-1) ^ (n-r)

theorem final_value (w : ℤ → K) {n : ℕ} {h : State} (v : Valid n h)
    (e : choices n h = ∅) :
    potential w n h = kernel w n (depth h) (cut n h) := by
  obtain ⟨_,hc,H⟩ := terminal_shape v e
  rw [mem_Ico] at hc
  rw [potential,← prod_range_mul_prod_Ico _ hc.2.le]
  have hL : (∏ i ∈ range (cut n h), w (h i)) =
      ∏ _i ∈ range (cut n h), w (depth h) := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [H i (by omega),ite_eq_left hi]
  have hR : (∏ i ∈ Ico (cut n h) n, w (h i)) =
      ∏ _i ∈ Ico (cut n h) n, w ((depth h:ℤ)-1) := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [H i hi.2,ite_eq_right (by omega)]
  rw [hL,hR,prod_const,prod_const,card_range,Nat.card_Ico,kernel]

theorem left_shift (f : ℕ → K) {a k : ℕ} (h : a ≤ k) :
    (∏ i ∈ Ico a (k+1), f (i+1)) * f a =
      (∏ i ∈ Ico a (k+1), f i) * f (k+1) := by
  rw [prod_Ico_add' f a (k+1) 1,← prod_Ico_succ_top (show a ≤ k+1 by omega),
    mul_comm,← prod_eq_prod_Ico_succ_bot (show a < k+1+1 by omega)]

theorem right_shift (f : ℕ → K) {k b : ℕ} (h : k < b) :
    (∏ i ∈ Ico (k+1) (b+1), f (i-1)) * f b =
      (∏ i ∈ Ico (k+1) (b+1), f i) * f k := by
  rw [← prod_Ico_add' (fun i => f (i-1)) k b 1]
  simp only [Nat.add_sub_cancel]
  rw [← prod_Ico_succ_top h.le,mul_comm _ (f k),
    ← prod_eq_prod_Ico_succ_bot (show k < b+1 by omega)]

end
end Clusteron
