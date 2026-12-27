import Errors

/-!
Exact distance of the design using every unordered pair once. We count
rows by their overlap with positive, negative and zero sign classes.
-/

namespace Shunt
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [LinearOrder V]

abbrev Pairs (V : Type) [LinearOrder V] := {p : V × V // p.1 < p.2}

def allPairs (p : Pairs V) : Finset V := {p.val.1,p.val.2}

def mark (x y : V → ℝ) (i : V) : ℤ := if y i < x i then 1 else 0

def total (x y : V → ℝ) : ℤ := ∑ i, mark x y i

def two (x y : V → ℝ) (i j : V) : ℤ := if Forced x y {i,j} then 1 else 0

omit [Fintype V] in
theorem two_eq (x y : V → ℝ) (i j : V) :
    two x y i j = 1 -
      (1 - mark x y i - mark y x i) * (1 - mark x y j - mark y x j) -
      mark x y i * mark y x j -
      mark y x i * mark x y j := by
  simp [two,Forced,Hit,mark]
  split_ifs <;> first | decide | (exfalso; grind)

omit [Fintype V] in
theorem two_self (x y : V → ℝ) (i : V) : two x y i i = mark x y i + mark y x i := by
  rw [two_eq]
  unfold mark
  split_ifs <;> first | decide | (exfalso; grind)

theorem count_half (x y : V → ℝ) :
    ((forcedRows allPairs x y).card : ℤ) =
      ∑ i, ∑ j, if i < j then two x y i j else 0 := by
  let S := univ.filter fun p : V × V => p.1 < p.2
  have h := sum_subtype (F := inferInstance) (p := fun p : V × V => p.1 < p.2) S
    (fun _ => by simp [S]) (fun p => two x y p.1 p.2)
  unfold S at h
  rw [sum_filter, Fintype.sum_prod_type] at h
  rw [h]
  unfold forcedRows
  rw [← sum_boole]
  rfl

theorem count_all (x y : V → ℝ) :
    (∑ i, ∑ j, two x y i j) =
      2 * (forcedRows allPairs x y).card + total x y + total y x := by
  have h (i j : V) : two x y i j =
      (if i < j then two x y i j else 0) + (if j < i then two x y j i else 0) +
      (if j = i then mark x y i + mark y x i else 0) := by
    have hs : two x y i j = two x y j i := by unfold two; rw [pair_comm]
    rcases lt_trichotomy i j with h | h | h
    · simp [h,h.not_gt,h.ne']
    · subst j; simp [two_self]
    · simp [h,h.not_gt,h.ne,hs]
  conv_lhs =>
    arg 2; ext i
    arg 2; ext j
    rw [h]
  have hr : (∑ i, ∑ j, if j < i then two x y j i else 0) =
      ∑ i, ∑ j, if i < j then two x y i j else 0 := sum_comm
  simp only [sum_add_distrib, hr, sum_ite_eq', mem_univ, ite_true]
  rw [count_half]
  unfold total
  ring

theorem count_formula (x y : V → ℝ) :
    2 * ((forcedRows allPairs x y).card : ℤ) =
      let p := total x y
      let q := total y x
      let n := (Fintype.card V : ℤ)
      n*n - (n-p-q)*(n-p-q) - 2*p*q - (p+q) := by
  have h := count_all x y
  simp_rw [two_eq, sum_sub_distrib, ← mul_sum] at h
  simp only [← sum_mul, sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul] at h
  unfold total at *
  dsimp
  linarith

omit [LinearOrder V] in
theorem total_bounds {x y : V → ℝ} (hne : x ≠ y) :
    0 ≤ total x y ∧ 0 ≤ total y x ∧ 1 ≤ total x y + total y x ∧
      total x y + total y x ≤ (Fintype.card V : ℤ) := by
  have hp (a b : V → ℝ) (i : V) : 0 ≤ mark a b i := by unfold mark; split <;> decide
  refine ⟨sum_nonneg fun _ _ => hp _ _ _, sum_nonneg fun _ _ => hp _ _ _, ?_⟩
  unfold total
  rw [← sum_add_distrib]
  constructor
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    refine le_trans ?_ (single_le_sum (f := fun j => mark x y j + mark y x j)
      (fun j _ => add_nonneg (hp _ _ _) (hp _ _ _)) (mem_univ i))
    rcases hi.lt_or_gt with h | h <;> simp [mark,h,h.not_gt]
  · have h : (∑ _ : V, (1 : ℤ)) = Fintype.card V := by simp
    rw [← h]
    apply sum_le_sum
    intro i _
    rcases lt_trichotomy (x i) (y i) with e | e | e
    · simp [mark,e,e.not_gt]
    · simp [mark,e]
    · simp [mark,e,e.not_gt]

theorem count_arithmetic (n p q w : ℤ) (hn : 5 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : 1 ≤ p + q) (h2 : p + q ≤ n)
    (hw : 2*w = n*n - (n-p-q)*(n-p-q) - 2*p*q - (p+q)) :
    n - 1 ≤ w := by
  by_cases h : p + q = 1
  · have hz : p = 0 ∨ q = 0 := by omega
    rcases hz with hz | hz
    · subst p; rw [show q = 1 by omega] at hw; nlinarith
    · subst q; rw [show p = 1 by omega] at hw; nlinarith
  · have ha : 0 ≤ (p+q-2)*(n-(p+q)) := mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ (p+q-2)*(n-5) := mul_nonneg (by omega) (by omega)
    have hz : 4 * (n - 1) - 1 ≤ 4 * w := by
      nlinarith [sq_nonneg (p-q)]
    omega

theorem all_pairs_coverage (hn : 5 ≤ Fintype.card V) (d : ℕ) :
    Coverage (allPairs (V := V)) d ↔ d ≤ Fintype.card V - 1 := by
  constructor
  · intro hc
    obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let x := fun i => if i = w then (1 : ℝ) else 0
    have hne : x ≠ 0 := by intro h; have := congrFun h w; simp [x] at this
    have h1 : total x 0 = 1 := by
      have he : ∀ i, mark x 0 i = if i = w then 1 else 0 := by
        intro i
        by_cases hi : i = w <;> simp [mark,x,hi]
      simp [total,he]
    have h0 : total 0 x = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : i = w <;> simp [mark,x,hi]
    have he := count_formula x 0
    dsimp at he
    rw [h1,h0] at he
    have hh : ((forcedRows allPairs x 0).card : ℤ) = Fintype.card V - 1 := by linarith
    have := hc _ _ hne
    omega
  · intro hd x y hne
    obtain ⟨hp,hq,h1,h2⟩ := total_bounds hne
    have hh := count_arithmetic _ _ _ _ (by exact_mod_cast hn) hp hq h1 h2 (count_formula x y)
    omega

end
end Shunt
