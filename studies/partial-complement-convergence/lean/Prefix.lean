import Convergence

noncomputable section
namespace Dispersion
open Finset


variable {r s : Seq} {x n k j : ℕ}

def Same (r s : Seq) (n : ℕ) : Prop := ∀ i ≤ n, r i = s i

theorem star_prefix (a : R r) (b : R s) (h : Same r s n)
    (u : star s x < s (n+1)) (v : star s x < r (n+1)) : star r x = star s x := by
  classical
  have w (y : ℕ) (hy : y ≤ star s x) : miss r y ↔ miss s y := by
    unfold miss
    apply not_congr
    constructor
    · rintro ⟨i,rfl⟩
      have t := a.2.1.lt_iff_lt.mp (hy.trans_lt v)
      exact ⟨i,(h i (by omega)).symm⟩
    rintro ⟨i,rfl⟩
    have t := b.2.1.lt_iff_lt.mp (hy.trans_lt u)
    exact ⟨i,h i (by omega)⟩
  have e : Nat.count (miss r) (star s x) = x := by
    apply Eq.trans _ (Nat.count_nth_of_infinite b.inf x)
    change Nat.count (miss r) (star s x) = Nat.count (miss s) (star s x)
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (filter_congr (fun y hy => w y (mem_range.mp hy).le))
  have z := (w _ le_rfl).mpr (Nat.nth_mem_of_infinite b.inf x)
  exact (congrArg (star r) e.symm).trans (Nat.nth_count z)

theorem agreement (a : R r) (b : R s) (h : Same r s n)
    (u : T s k < s (n+1)) (v : T s k < r (n+1)) : Same (T r) (T s) k := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have t := b.transpose.2.1.monotone hi
    change star r (T r i) = star s (T s i)
    rw [ih (by omega)]
    exact star_prefix a b h (t.trans_lt u) (t.trans_lt v)

theorem R.last (h : R s) (i j : ℕ) :
    T s (j+1) < s (i+1) ↔ gap (T s) j ≤ i := by
  have a := h.occ_star (T s j)
  have t := h.star_gt (h.iter_pos j)
  have b := h.occ_lt (i := i+1) (y := star s (T s j))
  have c := h.separate (T s j) (i+1)
  rw [gap,T]
  omega

theorem cutoff {s : Seq} (b : R s) (h : Dual (gap s) (gap (T s))) (n k : ℕ) :
    T s k < s (n+1) ↔ k ≤ gap s n := by
  cases k with
  | zero =>
    have t := b.2.1 (Nat.zero_lt_succ n)
    rw [b.1] at t
    exact iff_of_true t (Nat.zero_le _)
  | succ k => rw [b.last,← h.1]; rfl

theorem rank_dual {θ : ℝ} (h : 0 < θ) : Dual (gap (rank θ)) (gap (T (rank θ))) := by
  rw [rank_T h,rank,leftRank,gap_integral,gap_integral]
  exact opposite h

theorem rigidity {θ : ℝ} (a : R r) (b : 0 < θ) (h : Same r (rank θ) n)
    (v : rank θ (n+1) ≤ r (n+1)) : Same (T r) (T (rank θ)) (down θ n) := by
  have u := (cutoff (rank_R b) (rank_dual b) n (down θ n)).mpr
    (by rw [rank,gap_integral])
  exact agreement a (rank_R b) h u (u.trans_le v)

theorem unit_lower {θ : ℝ} (h : 1 ≤ θ) (n : ℕ) :
    leftRank θ⁻¹ n + n ≤ rank θ n := by
  have a : 0 < θ := by linarith
  have t : 0 < θ⁻¹ := by positivity
  have u (i : ℕ) : up θ⁻¹ i + 1 ≤ down θ i := by
    have v := (up_bounds t i).1
    have w := (down_bounds a i).2
    have g : (up θ⁻¹ i:ℝ) < i+1 := by
      exact v.trans_le (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h))
    have k : (i:ℝ)+1 ≤ down θ i := by
      have z : ((i:ℝ)+1) ≤ (i+1)*θ := le_mul_of_one_le_right (by positivity) h
      have v : i < down θ i := by exact_mod_cast (show (i:ℝ) < down θ i by linarith)
      exact_mod_cast v
    exact Nat.le_trans (show up θ⁻¹ i+1 ≤ i+1 by
      exact Nat.succ_le_succ (Nat.le_of_lt_succ (by exact_mod_cast g))) (by exact_mod_cast k)
  have f := sum_le_sum (s := range n) (fun i _ => u i)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at f
  unfold leftRank rank integrate area
  omega

theorem one_short {θ : ℝ} (a : R r) (b : 1 ≤ θ) (hn : 1 ≤ n) (h : Same r (rank θ) n)
    (v : r (n+1)+1 = rank θ (n+1)) : Same (T r) (T (rank θ)) (n+1) := by
  have t : 0 < θ := by linarith
  have w := unit_lower b (n+1)
  rw [← rank_T t] at w
  exact agreement a (rank_R t) h (by omega) (by omega)

end Dispersion
