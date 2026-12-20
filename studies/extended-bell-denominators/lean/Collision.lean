import Prime

noncomputable section
namespace ExtendedBell
open Finset


variable {p n m a j r : ℕ} [Fact p.Prime]

theorem val_sum {S : Finset ℕ} {f : ℕ → ℚ} {b : ℤ} (h : S.Nonempty)
    (u : ∀ x ∈ S, 0 < f x) (w : ∀ x ∈ S, b ≤ padicValRat p (f x)) :
    b ≤ padicValRat p (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert x S hx ih =>
    rw [sum_insert hx]
    have a := w x (mem_insert_self _ _)
    rcases S.eq_empty_or_nonempty with rfl|k
    · simpa using a
    have v (t : ℕ) (ht : t ∈ S) := u t (mem_insert_of_mem ht)
    have z := ih k v (fun t ht => w t (mem_insert_of_mem ht))
    exact (le_min a z).trans (padicValRat.min_le_padicValRat_add
      (add_pos (u _ (mem_insert_self _ _)) (sum_pos v k)).ne')

theorem minimum (a r : ℕ) (hj : j ≤ n)
    (w : ∀ i ≤ n, i ≠ j → padicValRat p (entry a r n j) < padicValRat p (entry a r n i)) :
    padicValRat p (rep a r (n+1)) = padicValRat p (entry a r n j) := by
  rw [rep_sum,← add_sum_erase _ _ (show j ∈ range (n+1) from mem_range.mpr (Nat.lt_succ_of_le hj))]
  rcases ((range (n+1)).erase j).eq_empty_or_nonempty with e|e
  · rw [e,sum_empty,add_zero]
  have t (i : ℕ) (hi : i ∈ (range (n+1)).erase j) : 0 < entry a r n i :=
    entry_pos _ _ (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2))
  have u := sum_pos t e
  have z := entry_pos a r hj
  apply padicValRat.add_eq_of_lt (add_pos z u).ne' z.ne' u.ne'
  apply val_sum e t
  intro i hi
  obtain ⟨b,c⟩ := mem_erase.mp hi
  exact w i (Nat.le_of_lt_succ (mem_range.mp c)) b

theorem early_factor (h : a < p) (u : j ≤ n) (w : n+1 < 2*(p-a)) :
    0 ≤ padicValRat p ((a+(n+1)).factorial:ℚ) -
       (padicValRat p ((a+j).factorial:ℚ) + padicValRat p ((a+(n-j+1)).factorial:ℚ)) := by
  rcases lt_or_ge (a+(n+1)) p with t|t
  · rw [val_first t,val_first (by omega),val_first (by omega)]; norm_num
  rw [val_once t (by omega)]
  rcases lt_or_ge (a+j) p with z|z
  · rw [val_first z]
    by_cases b : a+(n-j+1)<p
    · rw [val_first b]; norm_num
    rw [val_once (by omega) (by omega)]; norm_num
  rw [val_once z (by omega),val_first (by omega)]; norm_num

theorem early (h : a < p) (r : ℕ) (w : m < 2*(p-a)) :
    0 ≤ padicValRat p (rep a r m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [rep,initial,padicValRat.one]
    | succ n =>
      rw [rep_sum]
      apply val_sum (nonempty_range_iff.mpr (by omega))
        (fun j hj => entry_pos _ _ (Nat.le_of_lt_succ (mem_range.mp hj)))
      intro j hj
      have u := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [val_entry h _ u,padicValRat.of_nat]
      exact add_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (early_factor h u w))) (ih _ (mem_range.mp hj) (by omega))

theorem first_touch (h : a < p) (g : 0 < r) :
    padicValRat p (rep a r (p-a)) = 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p-a ≠ 0 by omega)
  have u : padicValRat p (rep a r (n+1)) = padicValRat p (entry a r n 0) := by
    apply minimum _ _ (Nat.zero_le _)
    intro i hi wi
    rw [entry,ker_zero,rep,initial,Nat.choose_zero_right,Nat.cast_one,one_mul,one_mul,
      padicValRat.one,val_entry h _ hi,val_once (by omega) (by omega),
      val_first (by omega),val_first (by omega),padicValRat.of_nat]
    have t := early h r (show i<2*(p-a) by omega)
    omega
  rw [hn,u,entry,ker_zero,rep,initial,Nat.choose_zero_right,Nat.cast_one,one_mul,one_mul,
    padicValRat.one]

end ExtendedBell
