import Edge

namespace Quadrant
noncomputable section
open Polynomial Finset
variable {i j n l s : ℕ} {r : Bool}

theorem cat_inc (n : ℕ) : catalan n ≤ catalan (n+1) := by
  rw [cat n]
  have q := single_le_sum (f:=fun i => catalan i * catalan (n-i))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self n))
  simpa only [Nat.sub_self,catalan_zero,mul_one] using q

theorem cat_pos (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n h => exact lt_of_lt_of_le h (cat_inc _)

theorem distribution (l n : ℕ) : Q true l n = Q false (l+1) n := by
  by_cases h : l+1 ≤ n
  · have e := same l (n-(l+1))
    rwa [A,B,Nat.add_sub_of_le h] at e
  rw [tiny (by omega),tiny (by omega)]

theorem first_two (l n : ℕ) (h : l+3 ≤ n) :
    (Q true l n).natDegree = n-l-2 ∧
    (Q true l n).coeff (n-l-2) = catalan (l+1) := by
  have t := high (l+1) (n-(l+1)) (by omega)
  rw [A,Nat.add_sub_of_le (by omega),show n-(l+1)-1=n-l-2 by omega,← distribution] at t
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero ((cap true l n).trans (by simp; omega))
    (t ▸ (cat_pos _).ne' : (Q true l n).coeff (n-l-2) ≠ 0),t⟩

def answer (l n : ℕ) : ℕ :=
  catalan (l+1) * (n-l-1).choose 2 + 2*(catalan (l+2)-catalan (l+1))

theorem formula (l n : ℕ) (h : l+4 ≤ n) :
    (Q true l n).coeff (n-l-3) = answer l n := by
  have e := closed (l+1) (n-l-1) (by omega)
  rw [A,show l+1+(n-l-1)=n by omega,show n-l-1-2=n-l-3 by omega,← distribution] at e
  exact e

theorem answer_pos (l n : ℕ) (h : l+4 ≤ n) : 0 < answer l n :=
  Nat.add_pos_left (Nat.mul_pos (cat_pos _) (Nat.choose_pos (by omega))) _

def Second (p : ℕ[X]) (v : ℕ) : Prop :=
  0 < p.natDegree ∧ p.coeff (p.natDegree-1) = v ∧ 0 < v

theorem journal (l n : ℕ) (h : l+4 ≤ n) : Second (Q true l n) (answer l n) := by
  rw [Second,(first_two _ _ (by omega)).1,show n-l-2-1=n-l-3 by omega,formula _ _ h]
  exact ⟨by omega,rfl,answer_pos _ _ h⟩

theorem coefficient_count (l n k : ℕ) : (Q true l n).coeff k =
    #((family n).filter (fun w => score true l w = k)) := by
  rw [Q,finsetSum_coeff]
  simp [coeff_X_pow,eq_comm,Finset.sum_boole]

theorem exact_count (l n : ℕ) (h : l+4 ≤ n) :
    #((family n).filter (fun w => score true l w = n-l-3)) = answer l n := by
  rw [← coefficient_count,formula _ _ h]


theorem cat_strict (n : ℕ) : catalan (n+1) < catalan (n+2) := by
  rw [cat (n+1),sum_range_succ,Nat.sub_self,catalan_zero,mul_one]
  have v := single_le_sum (f:=fun i => catalan i * catalan (n+1-i))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ n))
  simp only [catalan_zero,Nat.sub_zero,one_mul] at v
  exact lt_add_of_pos_left _ (lt_of_lt_of_le (cat_pos _) v)

theorem boundary (l : ℕ) :
    Second (Q true l (l+3)) (catalan (l+3)-catalan (l+1)) := by
  obtain ⟨deg,h⟩ := first_two l (l+3) le_rfl
  rw [show l+3-l-2=1 by omega] at deg h
  rw [Second,deg,show 1-1=0 by rfl]
  have e : ∀ w ∈ family (l+3), score true l w ≤ 1 := by
    intro w hw
    have t := score_bound true l [] w
    rw [List.length_nil,(info.mp (belongs.mp hw)).1] at t
    simp only [Bool.toNat_true] at t
    unfold score
    omega
  rw [Q,finsetSum_coeff] at h
  have w : (Q true l (l+3)).coeff 0 + (∑ x ∈ family (l+3), (X^score true l x : ℕ[X]).coeff 1)
      = catalan (l+3) := by
    rw [Q,finsetSum_coeff,← sum_add_distrib]
    have p (x : Word) (hx : x ∈ family (l+3)) :
        (X^score true l x : ℕ[X]).coeff 0 + (X^score true l x : ℕ[X]).coeff 1 = 1 := by
      have g := e x hx
      rcases (show score true l x=0 ∨ score true l x=1 by omega) with h'|h' <;> simp [h',coeff_one]
    rw [sum_congr rfl p,sum_const,size,smul_eq_mul,mul_one]
  rw [h] at w
  have v : catalan (l+1) < catalan (l+3) := lt_trans (cat_strict l) (cat_strict (l+1))
  omega

theorem constant_range (l n : ℕ) (h : n ≤ l+2) : Q true l n = ↑(catalan n) :=
  tiny (by simp; omega)

end
end Quadrant
