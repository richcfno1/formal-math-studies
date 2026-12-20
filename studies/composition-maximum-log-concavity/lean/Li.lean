import Marked

namespace FixedParts

noncomputable section

/-- The coefficient difference in Li's Conjecture 4 at the actual q. -/
def T (n c q : ℕ) : ℤ :=
  (multinomial n (c*n) q : ℤ) - multinomial n (c*n) (q-1)

theorem difference (n d q : ℕ) :
    (multinomial n d (q+1) : ℤ) - multinomial n d q = exactAt n (n+d) q := by
  have m := Finset.card_le_card (cap_subset n (n+d) q)
  rw [words_card,words_card,Int.natCast_add] at m
  have h : multinomial n d q ≤ multinomial n d (q+1) := by
    rw [coefficient,coefficient]
    exact m
  rw [← Int.natCast_sub h,exact_polynomial]

theorem li_shift (n c q : ℕ) : T n c (q+1) = (exactAt n ((c+1)*n) q : ℤ) := by
  rw [T,Nat.add_sub_cancel,difference,show (c+1)*n=n+c*n by ring]

theorem li_compositions (n c q : ℕ) (hq : 1 ≤ q) :
    T n c q = ((compositions n ((c+1)*n) q).card : ℤ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [li_shift,exact_card]

theorem li_strong (n c i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    T n c i * T n c (j+1) ≤ T n c (i+1) * T n c j := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [li_shift,li_shift,li_shift,li_shift]
  exact_mod_cast strong n ((c+1)*n) (show x ≤ y by omega)

theorem li_log_concave (n c q : ℕ) (hq : 1 ≤ q) :
    T n c q * T n c (q+2) ≤ T n c (q+1)^2 := by
  rw [sq]
  exact li_strong n c q (q+1) hq (Nat.le_succ _)

/-- Unimodality assertion of Conjecture 4, with no restrictions on n and c. -/
theorem conjecture4_unimodal (n c : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ MonotoneOn (T n c) (Set.Icc 1 r) ∧ AntitoneOn (T n c) (Set.Ici r) := by
  obtain ⟨r,inc,dec⟩ := unimodal n ((c+1)*n)
  refine ⟨r+1,by omega,?_,?_⟩
  · intro a ha b hb h
    rw [Set.mem_Icc] at ha hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [li_shift,li_shift]
    exact_mod_cast inc (show i ≤ r by omega) (show j ≤ r by omega) (by omega)
  intro a ha b hb h
  rw [Set.mem_Ici] at ha hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [li_shift,li_shift]
  exact_mod_cast dec (show r ≤ i by omega) (show r ≤ j by omega) (by omega)

/-- Recheck the previously known n=3, c=1 obstruction to mode location. -/
theorem known_example : T 3 1 1 = 0 ∧ T 3 1 2 = 1 ∧ T 3 1 3 = 6 ∧ T 3 1 4 = 3 := by
  have e : ∀ q, T 3 1 (q+1) = (exactAt 3 6 q : ℤ) := li_shift 3 1
  rw [e 0,e 1,e 2,e 3]
  decide

end

end FixedParts
