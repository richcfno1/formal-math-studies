import Mathlib.Tactic.Linarith

namespace ColumnHooks
open List

abbrev Down (l : List ℕ) := l.Pairwise (· ≥ ·)
def high (d : ℕ) (l : List ℕ) := l.filter fun a => decide (d < a)
def low (d : ℕ) (l : List ℕ) := l.filter fun a => decide (a ≤ d)

variable {d e : ℕ} {l u v : List ℕ}

@[simp] theorem mem_high (a : ℕ) : a ∈ high d l ↔ a ∈ l ∧ d < a := by simp [high]
@[simp] theorem mem_low (a : ℕ) : a ∈ low d l ↔ a ∈ l ∧ a ≤ d := by simp [low]

theorem cut (h : Down l) (d : ℕ) : high d l ++ low d l = l := by
  induction l with
  | nil => simp [high,low]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := pairwise_cons.mp h
    by_cases he : d < a
    · simpa [high,low,he,not_le.mpr he] using congrArg (a :: ·) (ih hl)
    · have hu : high d l = [] := by
        apply filter_eq_nil_iff.mpr
        intro b hb
        exact decide_eq_false (show ¬d < b by have := ha b hb; omega) |>.symm ▸ Bool.false_ne_true
      have hw : low d l = l := by simpa [hu] using ih hl
      unfold high at hu; unfold low at hw
      simp [high,low,he,le_of_not_gt he,hu,hw]

theorem split_cut (hu : ∀ a ∈ u, d < a) (hv : ∀ a ∈ v, a ≤ d) :
    high d (u ++ v) = u ∧ low d (u ++ v) = v := by
  have h₁ : high d u = u := filter_eq_self.mpr fun a ha => decide_eq_true (hu a ha)
  have h₂ : high d v = [] :=
    filter_eq_nil_iff.mpr fun a ha he => not_lt_of_ge (hv a ha) (of_decide_eq_true he)
  have h₃ : low d u = [] :=
    filter_eq_nil_iff.mpr fun a ha he => not_le_of_gt (hu a ha) (of_decide_eq_true he)
  have h₄ : low d v = v := filter_eq_self.mpr fun a ha => decide_eq_true (hv a ha)
  unfold high low at *
  simp only [filter_append, h₁,h₂,h₃,h₄,append_nil,nil_append,and_self]

theorem length_low (l : List ℕ) (h : d ≤ e) : (low d l).length ≤ (low e l).length := by
  induction l with
  | nil => simp [low]
  | cons a l ih =>
    unfold low at *
    simp only [filter_cons, decide_eq_true_eq]
    split <;> split <;> simp_all only [length_cons] <;> omega

theorem sum_succ (l : List ℕ) :
    (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [map_cons,sum_cons,ih,length_cons]; omega

theorem restore (hl : ∀ a ∈ l, 0 < a) : (l.map Nat.pred).map Nat.succ = l := by
  rw [map_map]
  conv_rhs => rw [← map_id l]
  exact map_inj_left.mpr fun a ha => Nat.succ_pred_eq_of_pos (hl a ha)

end ColumnHooks
