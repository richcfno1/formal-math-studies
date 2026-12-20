import OddGap

noncomputable section
namespace Up
open Polynomial Finset

open scoped Classical
variable {r d : ℕ} {x y : ℝ}

theorem root (r d : ℕ) (x : ℝ) :
    x ∈ (core r d).roots ↔ value r d x = height r d := by
  rw [mem_roots (core_monic r d).1.ne_zero,IsRoot,core_eval,sub_eq_zero]

theorem many (T : Finset ℝ) (c : T.card = d+1)
    (e : ∀ x ∈ T, value r d x = height r d) : (core r d).Splits := by
  have h : T ⊆ (core r d).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,root]
    exact e x hx
  rw [splits_iff_card_roots]
  exact le_antisymm (card_roots' _) ((core_monic r d).2.trans c.symm ▸
    ((card_le_card h).trans (Multiset.toFinset_card_le _)))

theorem one_split (r : ℕ) : (core r 1).Splits := by
  obtain ⟨x,_,p,_,_,e⟩ := odd_gap r (show Odd 1 by decide)
  apply many {x,(r:ℝ)+1+1}
  · exact card_pair (by linarith [Nat.cast_nonneg (α := ℝ) r])
  intro y hy
  simpa [e] using hy

theorem two_split (p : x < y) (q : y < r+2+1) (e : Pair r 2 x y) : (core r 2).Splits := by
  apply many {x,y,(r:ℝ)+2+1}
  · rw [card_insert_of_notMem (by simp [p.ne,(p.trans q).ne]),card_pair q.ne]
  intro z hz
  apply (e z).mpr
  simpa using hz

theorem three_split (hr : 3 ≤ r) : (core r 2).Splits := by
  by_cases g : r = 3
  · subst r
    exact two_split (by norm_num) (by norm_num) boundary
  obtain ⟨x,y,a,b,c,e,f,_⟩ := large (d := 2) (by decide) le_rfl hr (by simp [g])
  have u : (3:ℝ) ≤ r := by exact_mod_cast hr
  exact two_split (by linarith) (by linarith) f

theorem measure (s : (core r d).Splits) (x y : ℝ)
    (a : value r d x = 0) (b : value r d y = 0) :
    ((core r d).roots.map (fun t => (x-t)*(y-t))).prod = height r d * height r d := by
  rw [Multiset.prod_map_mul]
  have v (x : ℝ) (e : value r d x = 0) :
      ((core r d).roots.map (fun t => x-t)).prod = -height r d := by
    have g := s.eval_eq_prod_roots x
    rw [core_eval,e,zero_sub,(core_monic r d).1.leadingCoeff,one_mul] at g
    exact g.symm
  rw [v x a,v y b,neg_mul_neg]

theorem nonempty (s : (core r d).Splits) : (core r d).roots ≠ 0 := by
  intro h
  have e := s.natDegree_eq_card_roots
  rw [h,Multiset.card_zero,(core_monic r d).2] at e
  omega

theorem not_two_split (hr : r < 3) : ¬ (core r 2).Splits := by
  intro h
  have e := alone (d := 2) (r := r) (by decide) (by omega)
  let a := (r:ℝ)+1
  have f : value r 2 a = 0 := by simpa [a] using value_zero r 2 (i := 0) (by decide)
  have g : value r 2 0 = 0 := by simp [value]
  have q := Multiset.prod_map_lt_prod_map (nonempty h)
    (fun t => (a-t)*(a-t)) (fun t => (0-t)*(0-t))
  rw [measure h _ _ f f,measure h _ _ g g] at q
  apply lt_irrefl _ (q ?_ ?_)
  all_goals
    intro x hx
    rw [(e x).mp ((root _ _ _).mp hx)]
    unfold a
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem long_gap (r : ℕ) (hd : 3 ≤ d) : ¬ (core r d).Splits := by
  intro h
  let a := (r:ℝ)+1
  have f : value r d a = 0 := by simpa [a] using value_zero r d (i := 0) (by omega)
  have g : value r d (a+1) = 0 := by simpa [a] using value_zero r d (i := 1) (by omega)
  have k : value r d (a+2) = 0 := by simpa [a] using value_zero r d (i := 2) (by omega)
  have q := Multiset.prod_map_lt_prod_map (nonempty h)
    (fun t => (a-t)*(a+2-t)) (fun t => (a+1-t)*(a+1-t))
  rw [measure h _ _ f k,measure h _ _ g g] at q
  apply lt_irrefl _ (q ?_ ?_)
  · intro x hx
    rcases lt_or_ge x a with u|u
    · exact mul_pos (sub_pos.mpr u) (sub_pos.mpr (by linarith))
    have e := right_unique u ((root _ _ _).mp hx)
    have v : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold a
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  intro t _
  nlinarith

theorem classification (r d : ℕ) :
    (poly r d).Splits ↔ d ≤ 1 ∨ d = 2 ∧ 3 ≤ r := by
  rw [split_iff]
  by_cases h : 3 ≤ d
  · exact iff_of_false (long_gap r h) (by omega)
  have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact iff_of_true (Splits.of_natDegree_le_one (core_monic _ _).2.le) (by omega)
  · exact iff_of_true (one_split _) (by omega)
  by_cases t : 3 ≤ r
  · exact iff_of_true (three_split t) (by omega)
  exact iff_of_false (not_two_split (by omega)) (by omega)
end Up
