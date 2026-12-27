import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Finite nonnegative measures on levels 0 through n. Prefixes stop strictly
before the given cut and suffixes include it. All masses are unnormalized. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}

abbrev Level (n : ℕ) := Fin (n + 1)
abbrev Marg (n : ℕ) := Level n → ℝ
abbrev Tab (n : ℕ) := Level n → Level n → ℝ

def total (p : Marg n) : ℝ := ∑ i, p i

def pre (p : Marg n) (k : ℕ) : ℝ := ∑ i, if i.val < k then p i else 0

def post (p : Marg n) (k : ℕ) : ℝ := total p - pre p k

def row (w : Tab n) : Marg n := fun i => total (w i)

def col (w : Tab n) : Marg n := fun j => ∑ i, w i j

def trans (w : Tab n) : Tab n := fun i j => w j i

def Nonneg (w : Tab n) : Prop := ∀ i j, 0 ≤ w i j

/-- Loss when the treated outcome j is strictly below d(i). -/
abbrev Rule (n : ℕ) := Level n → ℕ

structure ValidRule (d : Rule n) : Prop where
  mono : Monotone d
  top : ∀ i, d i ≤ n+1

def rev (d : Rule n) : Rule n := fun j =>
  univ.sup fun i : Level n => if d i ≤ j.val then i.val+1 else 0

def edge (n : ℕ) (d : Rule n) := univ.sup fun i : Level n =>
  if d i < n+1 then i.val+1 else 0

theorem edge_le (d : Rule n) : edge n d ≤ n+1 := by
  unfold edge
  exact Finset.sup_le fun i _ => by split <;> omega

theorem edge_spec {d : Rule n} (hd : ValidRule d) (i : Level n) :
    i.val < edge n d ↔ d i < n+1 := by
  rw [edge,Finset.lt_sup_iff]
  constructor
  · rintro ⟨j,_,hj⟩
    split at hj
    next h => exact (hd.mono (show i ≤ j from Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hj))).trans_lt h
    · omega
  · exact fun h => ⟨i,mem_univ _,by simp [h]⟩

theorem rev_spec {d : Rule n} (hd : ValidRule d) (i j : Level n) :
    i.val < rev d j ↔ d i ≤ j.val := by
  unfold rev
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨k,_,hk⟩
    split at hk
    next h => exact (hd.mono (show i ≤ k from Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hk))).trans h
    · omega
  · exact fun h => ⟨i,mem_univ _,by simp [h]⟩

theorem ValidRule.reverse {d : Rule n} (hd : ValidRule d) : ValidRule (rev d) := by
  constructor
  · intro i j hij
    by_contra! hf
    unfold rev at hf
    obtain ⟨k,_,hk⟩ := Finset.lt_sup_iff.mp hf
    split at hk
    next h =>
      have hh := (rev_spec hd k j).mpr (h.trans hij)
      unfold rev at hh
      omega
    · omega
  · exact fun _ => Finset.sup_le fun i _ => by split <;> omega

theorem rev_rev {d : Rule n} (hd : ValidRule d) : rev (rev d) = d := by
  funext i
  have h (j : Level n) : j.val < rev (rev d) i ↔ j.val < d i := by
    rw [rev_spec hd.reverse, ← Nat.not_lt,rev_spec hd]; omega
  have ha := hd.top i
  have hb := hd.reverse.reverse.top i
  rcases lt_trichotomy (rev (rev d) i) (d i) with hlt|he|hlt
  · exact False.elim ((Nat.lt_irrefl _) ((h ⟨_,hlt.trans_le ha⟩).mpr hlt))
  · exact he
  · exact False.elim ((Nat.lt_irrefl _) ((h ⟨_,hlt.trans_le hb⟩).mp hlt))

theorem cap_spec {d : Rule n} (hd : ValidRule d) (k : Level n) :
    ∃ j : Level n, j.val = min k.val (edge n d) ∧ d j = d k := by
  by_cases h : k.val ≤ edge n d
  · exact ⟨k,(min_eq_left h).symm,rfl⟩
  let j : Level n := ⟨edge n d,by omega⟩
  have hj : j.val = edge n d := rfl
  have ha := edge_spec hd k
  have hb := edge_spec hd j
  exact ⟨j,hj.trans (min_eq_right (le_of_not_ge h)).symm,by
    have := hd.top j; have := hd.top k; omega⟩

def loss (d : Rule n) (w : Tab n) : ℝ := ∑ i, pre (w i) (d i)

variable {p q : Marg n} {w : Tab n}

theorem total_nn (hp : ∀ i, 0 ≤ p i) : 0 ≤ total p := sum_nonneg fun i _ => hp i

theorem pre_zero (p : Marg n) : pre p 0 = 0 := by simp [pre]

theorem pre_full (p : Marg n) : pre p (n+1) = total p := by
  exact sum_congr rfl fun i _ => ite_eq_left i.isLt

theorem pre_step (p : Marg n) (i : Level n) :
    pre p (i.val+1) = pre p i.val + p i := by
  have h : p i = ∑ j, if i = j then p j else 0 := by simp
  rw [h]
  rw [pre, pre, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp
  · rw [ite_eq_right he, add_zero]
    have hij : i.val ≠ j.val := fun heq => he (Fin.ext heq)
    simp only [show j.val < i.val+1 ↔ j.val < i.val by omega]

theorem pre_mono (hp : ∀ i, 0 ≤ p i) {k l : ℕ} (h : k ≤ l) : pre p k ≤ pre p l := by
  refine sum_le_sum fun i _ => ?_
  by_cases ha : i.val < k
  · simp [ha, ha.trans_le h]
  · rw [ite_eq_right ha]; split <;> simp [hp i]

theorem pre_nn (hp : ∀ i, 0 ≤ p i) (k : ℕ) : 0 ≤ pre p k := by
  rw [← pre_zero p]; exact pre_mono hp (Nat.zero_le _)

theorem pre_le (hp : ∀ i, 0 ≤ p i) (k : ℕ) : pre p k ≤ total p := by
  refine sum_le_sum fun i _ => ?_
  split <;> simp [hp i]

theorem pre_sub (p q : Marg n) (k : ℕ) : pre (p - q) k = pre p k - pre q k := by
  rw [pre, pre, pre, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; split <;> simp

theorem total_sub (p q : Marg n) : total (p - q) = total p - total q := by
  simp [total, sum_sub_distrib]

theorem post_sub (p q : Marg n) (k : ℕ) : post (p - q) k = post p k - post q k := by
  rw [post, total_sub, pre_sub, post, post]; ring

theorem post_nn (hp : ∀ i, 0 ≤ p i) (k : ℕ) : 0 ≤ post p k :=
  sub_nonneg.mpr (pre_le hp _)

theorem pre_comp (h : ∀ i, p i ≤ q i) (k : ℕ) : pre p k ≤ pre q k :=
  sub_nonneg.mp ((pre_sub q p k) ▸ pre_nn (p := q-p) (fun i => sub_nonneg.mpr (h i)) k)

theorem post_comp (h : ∀ i, p i ≤ q i) (k : ℕ) : post p k ≤ post q k :=
  sub_nonneg.mp ((post_sub q p k) ▸ post_nn (p := q-p) (fun i => sub_nonneg.mpr (h i)) k)

theorem total_comp (h : ∀ i, p i ≤ q i) : total p ≤ total q :=
  sum_le_sum fun i _ => h i

theorem telescope (g : ℕ → ℝ) {k : ℕ} (hk : k ≤ n+1) :
    pre (n := n) (fun i => g (i.val + 1) - g i.val) k = g k - g 0 := by
  induction k with
  | zero => rw [pre_zero, sub_self]
  | succ k ih =>
    rw [pre_step _ (⟨k, hk⟩ : Level n)]
    change pre _ k + (g (k+1) - g k) = _
    rw [ih (by omega)]
    ring

theorem sum_step (g : ℕ → ℝ) :
    (∑ i : Level n, (g (i.val+1) - g i.val)) = g (n+1) - g 0 := by
  simpa only [pre_full, total] using telescope (n := n) g (k := n+1) le_rfl

theorem trans_row (w : Tab n) : row (trans w) = col w := rfl
theorem trans_col (w : Tab n) : col (trans w) = row w := rfl

theorem total_row (w : Tab n) : total (row w) = total (col w) := by
  simp only [total, row, col]; exact sum_comm

theorem row_nn (h : Nonneg w) (i : Level n) : 0 ≤ row w i := total_nn (h i)

theorem col_nn (h : Nonneg w) (i : Level n) : 0 ≤ col w i := sum_nonneg fun j _ => h j i

theorem pre_col (w : Tab n) (k : ℕ) : pre (col w) k = ∑ i, pre (w i) k := by
  simp only [pre, col]
  rw [sum_comm (f := fun i j => if j.val < k then w i j else (0:ℝ))]
  exact sum_congr rfl fun _ _ => by rw [sum_ite_irrel, sum_const_zero]

theorem loss_nn (h : Nonneg w) (d : Rule n) : 0 ≤ loss d w :=
  sum_nonneg fun i _ => pre_nn (h i) _

theorem loss_le (h : Nonneg w) (d : Rule n) : loss d w ≤ total (row w) :=
  sum_le_sum fun i _ => pre_le (h i) _

theorem loss_flip (w : Tab n) {d : Rule n} (hd : ValidRule d) :
    loss d w + loss (rev d) (trans w) = total (row w) := by
  simp only [loss, pre, trans, row, total]
  rw [sum_comm (f := fun i j => if j.val < rev d i then w j i else (0:ℝ)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val < d i
  · rw [ite_eq_left h, ite_eq_right (fun hh => (Nat.not_le.mpr h) ((rev_spec hd i j).mp hh)), add_zero]
  · rw [ite_eq_right h, ite_eq_left ((rev_spec hd i j).mpr (le_of_not_gt h)), zero_add]

/-- A single threshold cut lower bounds loss for any coupling. -/
theorem cut_le (h : Nonneg w) (k : Level n) {d : Rule n} (hd : ValidRule d) :
    pre (col w) (d k) - pre (row w) k.val ≤ loss d w := by
  rw [pre_col, pre, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.val < k.val
  · rw [ite_eq_left hi]
    exact (sub_nonpos.mpr (pre_le (h i) _)).trans (pre_nn (h i) _)
  · rw [ite_eq_right hi, sub_zero]
    exact pre_mono (h i) (hd.mono (show k ≤ i from Fin.le_iff_val_le_val.mpr (le_of_not_gt hi)))

end IV
