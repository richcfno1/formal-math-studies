import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Net shares are measured in units of the total uniform-price revenue.
A survivor set contains exactly s of the n promised rebates. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

abbrev Bids := ℕ → ℝ
abbrev Rule := Bids → ℝ

def Ranked (n : ℕ) (v : Bids) := Antitone v ∧ (∀ i, 0 ≤ v i) ∧ v n = 0

def eraseBid (v : Bids) (i : ℕ) : Bids := fun j => v (if j < i then j else j+1)

def issue (F : Rule) (v : Bids) (i : ℕ) := F (eraseBid v i)

def amount (F : Rule) (v : Bids) (S : Finset ℕ) := ∑ i ∈ S, issue F v i

def Survives (n s : ℕ) (S : Finset ℕ) := S ⊆ range n ∧ S.card = s

/-- A general anonymous rule independent of the recipient's own bid.
At most n-s payments fail. The budget counts all promises. -/
structure Secure (n m s : ℕ) (B T : ℝ) (F : Rule) : Prop where
  nn : ∀ v, Ranked n v → ∀ i < n, 0 ≤ issue F v i
  budget : ∀ v, Ranked n v → amount F v (range n) ≤ B*v m
  paid : ∀ v, Ranked n v → ∀ S, Survives n s S → T*v m ≤ amount F v S

def step (k : ℕ) : Bids := fun i => if i < k then 1 else 0

def block (k : ℕ) (x y : ℝ) (i : ℕ) := if i < k then x else y

def total (n k : ℕ) (x y : ℝ) : ℝ := k*x + (n-k)*y

def firstPaid (s k : ℕ) (x y : ℝ) : ℝ :=
  if k < s then total s k x y else s*x

def Readout (F : Rule) (k : ℕ) : ℝ := F (step (k-1))

theorem head_survives (hs : s ≤ n) : Survives n s (range s) :=
  ⟨range_mono hs,card_range _⟩

theorem longer {F : Rule} {B T : ℝ} (h : Secure n m s B T F) (v : Bids) (hv : Ranked n v)
    (S : Finset ℕ) (hs : S ⊆ range n) (hc : s ≤ S.card) : T*v m ≤ amount F v S := by
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq hc
  exact (h.paid v hv A ⟨ha.trans hs,he⟩).trans
    (sum_le_sum_of_subset_of_nonneg ha (fun i hi _ => h.nn v hv i (mem_range.mp (hs hi))))

theorem ranked_step (hk : k ≤ n) : Ranked n (step k) := by
  refine ⟨?_,?_,by simp [step,Nat.not_lt.mpr hk]⟩
  · intro i j hij
    by_cases hj : j < k
    · simp [step,hj,hij.trans_lt hj]
    · simp [step,hj]; split <;> norm_num
  · intro i; unfold step; split <;> norm_num

theorem erase_step (i k : ℕ) :
    eraseBid (step k) i = if i < k then step (k-1) else step k := by
  funext j
  unfold eraseBid step
  split_ifs <;> simp only <;> split_ifs <;> first | rfl | omega

theorem issue_step (F : Rule) (i k : ℕ) :
    issue F (step k) i = block k (Readout F k) (Readout F (k+1)) i := by
  simp only [issue,erase_step,block,Readout,Nat.add_sub_cancel]
  split <;> rfl

theorem sum_block (hk : k ≤ n) (x y : ℝ) :
    ∑ i ∈ range n, block k x y i = total n k x y := by
  have hf : (range n).filter (fun i => i < k) = range k := by
    ext i; simp only [mem_filter,mem_range]; omega
  have hg : (range n).filter (fun i => ¬i < k) = range n \ range k := by
    ext i; simp
  unfold block
  rw [sum_ite,hf,hg,sum_const,sum_const,card_sdiff_of_subset (range_mono hk),
    card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hk]
  rfl

theorem sum_head (s k : ℕ) (x y : ℝ) :
    ∑ i ∈ range s, block k x y i = firstPaid s k x y := by
  rw [firstPaid]
  split
  next h => exact sum_block h.le _ _
  next h =>
    unfold block
    rw [sum_congr rfl (g := fun _ => x) (fun i hi => ite_eq_left
      ((mem_range.mp hi).trans_le (le_of_not_gt h))),sum_const,card_range,nsmul_eq_mul]

theorem spend_step (F : Rule) (hk : k ≤ n) :
    amount F (step k) (range n) = total n k (Readout F k) (Readout F (k+1)) := by
  simp only [amount,issue_step]; exact sum_block hk _ _

theorem receive_step (F : Rule) (k s : ℕ) :
    amount F (step k) (range s) = firstPaid s k (Readout F k) (Readout F (k+1)) := by
  simp only [amount,issue_step]; exact sum_head _ _ _ _

end Rebate
