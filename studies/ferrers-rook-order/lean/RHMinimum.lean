import RHCompare

/-! # The lower envelope at fixed board area -/

namespace Rook
open Finset
noncomputable section
variable {n q r : ℕ} {b c : Board n} {f : ℕ → ℝ}

/-- Exactly q full columns, preceded by a column of height r. -/
def strip (n q r : ℕ) : Board n := fun i =>
  (if n ≤ q+i.val then n else 0) + if n = q+i.val+1 then r else 0

theorem strip_ferrers (q : ℕ) (hr : r ≤ n) : Ferrers (strip n q r) := by
  constructor
  · intro i j hij
    unfold strip
    split_ifs <;> omega
  intro i
  unfold strip
  split_ifs <;> omega

theorem strip_area (hq : q ≤ n) (hr : q = n → r = 0) :
    area (strip n q r) = q*n+r := by
  have he : (∑ i : Fin n, if n = q+i.val+1 then r else 0) = r := by
    rcases eq_or_lt_of_le hq with e | l
    · simp [hr e]
    let p : Fin n := ⟨n-1-q,by omega⟩
    rw [sum_eq_single_of_mem p (mem_univ _), ite_eq_left (by simp only [p]; omega)]
    exact fun i _ hi => ite_eq_right (fun he => hi (Fin.ext (by simp only [p]; omega)))
  unfold area strip
  rw [sum_add_distrib,he]
  have hx := congrArg (fun m => m*n) (upper_count q hq)
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at hx
  rw [hx]

theorem strip_reach (r : ℕ) (hq : q ≤ n)
    (σ : Assignment n) : hits (strip n q r) σ = q ∨ hits (strip n q r) σ = q+1 := by
  let g (i : Fin n) : ℕ := if n = q+i.val+1 ∧ n ≤ r+(σ i).val then 1 else 0
  have he (i : Fin n) : cell (strip n q r) σ i =
      (if n ≤ q+i.val then 1 else 0) + g i := by
    unfold cell strip g
    split_ifs <;> omega
  have hu : (∑ i, g i) ≤ 1 := by
    by_cases h : ∃ i, g i ≠ 0
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · unfold g
        split <;> omega
      · intro j _ hji
        unfold g at hi ⊢
        split at hi
        · exact ite_eq_right (fun h => hji (Fin.ext (by omega)))
        contradiction
    push Not at h
    simp [h]
  simp only [hits,he,sum_add_distrib,upper_count q hq]
  omega

def line (q : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  f q + ((j:ℝ) - q) * (f (q+1) - f q)

theorem line_order (hf : ConvexCost f) (q i : ℕ) : line q f i ≤ f i := by
  have hm : Monotone (fun j => f (j+1) - f j) := by
    apply monotone_nat_of_le_succ
    intro j
    have := hf j
    unfold second at this
    change f (j+1) - f j ≤ f (j+2) - f (j+1)
    linarith
  unfold line
  rcases le_total q i with h | h
  · induction i, h using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he := hm hi
      simp only at he
      rw [Nat.cast_succ]
      linarith
  · suffices ∀ d, ∀ j, j+d=q → f q + ((j:ℝ) - q) * (f (q+1)-f q) ≤ f j from
      this (q-i) i (by omega)
    intro d
    induction d with
    | zero => intro j h; simp [show j = q by omega]
    | succ d ih =>
      intro j h
      have he := hm (show j ≤ q by omega)
      simp only at he
      have hl := ih (j+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one] at hl
      linarith

theorem line_equal (hb : Ferrers b) (hc : Ferrers c) (he : area b = area c)
    (q : ℕ) (f : ℕ → ℝ) : score b (line q f) = score c (line q f) := by
  obtain ⟨a,ha,ha',hfin⟩ := maximum_exists hb
  have hz (j : ℕ) : second (line q f) j = 0 := by
    simp [second,line]
    ring
  have hv : ConvexCost (line q f) := fun j => (hz j).ge
  have hflat : FlatAt a (line q f) := fun i _ _ => hz i
  exact ((convex_order hb ha (final_order hb ha ha'.symm hfin) hv).2.1.mpr
    (Or.inr hflat)).trans ((convex_order hc ha
    (final_order hc ha (ha'.trans he).symm hfin) hv).2.1.mpr (Or.inr hflat)).symm

theorem minimum (hb : Ferrers b) (he : area b = q*n+r)
    (hq : q ≤ n) (hr : r ≤ n) (hr' : q = n → r = 0) (hf : ConvexCost f) :
    score (strip n q r) f ≤ score b f := by
  have hstrip : score (strip n q r) f = score (strip n q r) (line q f) := by
    refine sum_congr rfl fun σ _ => ?_
    rcases strip_reach r hq σ with h | h <;> simp [h,line]
  rw [hstrip,line_equal (strip_ferrers q hr) hb ((strip_area hq hr').trans he.symm)]
  exact sum_le_sum fun _ _ => line_order hf _ _

end
end Rook
