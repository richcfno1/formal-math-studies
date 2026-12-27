import Laws

/-! Remove one name while preferentially assigning its success to the
largest portfolio counts. The same choice preserves every subset cut. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}

def dropCall (C : VectorR) (x : ℝ) (j : ℕ) := max (C (j+1)) (C j-x)
def used (C : VectorR) (x : ℝ) (j : ℕ) := min x (tail C j)
def share (C : VectorR) (x : ℝ) (j : ℕ) := used C x j - used C x (j+1)

theorem Valid.nonneg (h : Valid A p C) (j : ℕ) : 0 ≤ C j := by
  have hm : Antitone C := antitone_nat_of_succ_le (fun k => sub_nonneg.mp (h.nn k))
  exact (h.ends (A.card+j) (by omega)).symm.le.trans (hm (by omega))

theorem Valid.bound (h : Valid A p C) (j : ℕ) : C j ≤ C 0 :=
  (antitone_nat_of_succ_le (f := C) (fun k => sub_nonneg.mp (h.nn k))) (Nat.zero_le _)

theorem Valid.rest (h : Valid (insert i A) p C) (hi : i ∉ A) :
    C A.card ≤ p i := by
  have h₁ := h.cuts A (subset_insert i A)
  rw [h.mean,sum_insert hi] at h₁
  exact le_of_add_le_add_right h₁

theorem Valid.first (h : Valid (insert i A) p C) : p i ≤ tail C 0 := by
  have h₁ := h.cuts {i} (singleton_subset_iff.mpr (mem_insert_self i A))
  simp only [card_singleton,sum_singleton] at h₁
  exact le_sub_iff_add_le'.mpr h₁

theorem drop_zero (h : Valid (insert i A) p C) : dropCall C (p i) 0 = C 0-p i :=
  max_eq_right (le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp h.first))

theorem drop_eq (C : VectorR) (x : ℝ) (j : ℕ) :
    dropCall C x j = C j - used C x j := by
  unfold dropCall used tail
  rcases le_total x (C j-C (j+1)) with hz|hz
  · rw [min_eq_left hz,max_eq_right (by linarith)]
  · rw [min_eq_right hz,max_eq_left (by linarith)]; ring

theorem share_eq (C : VectorR) (x : ℝ) (j : ℕ) :
    tail (dropCall C x) j = tail C j-share C x j := by
  rw [tail,drop_eq,drop_eq,tail,share]
  ring

theorem share_nn (h : Valid A p C) (x : ℝ) (j : ℕ) : 0 ≤ share C x j :=
  sub_nonneg.mpr (min_le_min le_rfl (h.convex j))

theorem share_le (h : Valid A p C) (x : ℝ) (j : ℕ) :
    share C x j ≤ tail C j - tail C (j+1) := by
  unfold share used
  rcases le_total x (tail C (j+1)) with hx|hx
  · rw [min_eq_left hx,min_eq_left (hx.trans (h.convex j))]
    linarith [h.convex j]
  · rw [min_eq_right hx]
    exact sub_le_sub (min_le_right _ _) le_rfl

theorem share_fits (h : Valid A p C) (x : ℝ) (j : ℕ) :
    share C x j ≤ atom (dropCall C x) j := by
  cases j with
  | zero => rw [atom,share_eq]; linarith [h.one 0]
  | succ j => rw [atom,share_eq,share_eq]; linarith [share_le h x j]

theorem Valid.drop (h : Valid (insert i A) p C) (hi : i ∉ A) :
    Valid A p (dropCall C (p i)) := by
  constructor
  · rw [drop_zero h,h.mean,sum_insert hi]; ring
  · intro j hj
    have hm : Antitone C := antitone_nat_of_succ_le (fun k => sub_nonneg.mp (h.nn k))
    rw [dropCall,h.ends (j+1) (by rw [card_insert_of_notMem hi]; omega)]
    exact max_eq_left (sub_nonpos.mpr ((hm hj).trans (h.rest hi)))
  · intro j
    rw [share_eq]
    linarith [h.nn (j+1), share_le h (p i) j]
  · intro j
    rw [share_eq]
    linarith [h.one j,share_nn h (p i) j]
  · intro j
    rw [share_eq,share_eq]
    linarith [share_le h (p i) j, share_nn h (p i) (j+1)]
  · intro B hB
    have h₀ : i ∉ B := fun hb => hi (hB hb)
    have he := h.cuts (insert i B) (insert_subset_insert i hB)
    rw [card_insert_of_notMem h₀,sum_insert h₀] at he
    rw [drop_zero h,dropCall,← max_add_add_right,max_le_iff]
    constructor <;> linarith [h.cuts B (hB.trans (subset_insert i A))]

end Risk
