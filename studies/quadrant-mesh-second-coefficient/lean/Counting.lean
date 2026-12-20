import Family
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace Quadrant
noncomputable section
open Polynomial Finset
variable {i j n l s : ℕ} {r : Bool}

theorem cat (n : ℕ) :
    catalan (n+1) = ∑ i ∈ range (n+1), catalan i * catalan (n-i) := by
  rw [catalan_succ,← Fin.sum_univ_eq_sum_range]

theorem size (n : ℕ) : #(family n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [empty]
    | succ n =>
      have q := convolution (fun _ => (1:ℕ)) n
      simp only [sum_const,smul_eq_mul,mul_one] at q
      rw [q,cat]
      refine sum_congr rfl ?_
      intro i hi
      simp only [mem_range] at hi
      rw [ih _ hi,ih (n-i) (by omega)]

def Q (r : Bool) (l n : ℕ) : ℕ[X] := ∑ w ∈ family n, X ^ score r l w

theorem score_bound (r : Bool) (l : ℕ) (p w : Word) :
    scan r l p w ≤ p.length + w.length - max p.length (l+1) - r.toNat := by
  induction w generalizing p with
  | nil => rw [scan]; omega
  | cons x b ih =>
    have h := ih (x::p)
    rw [List.length_cons] at h
    rw [scan,List.length_cons]
    split
    next m =>
      obtain ⟨u,g,y,hy,e⟩ := m
      have t : l < p.length := by
        have f := List.length_filter_le (fun z => decide (x<z)) p
        have k : (p.filter (x < ·)).length ≠ p.length := by
          intro hn
          have q := (List.length_filter_eq_length_iff.mp hn) y hy
          simp at q
          omega
        omega
      have v : r.toNat ≤ b.length := by
        rcases u with rfl|⟨z,hz,_⟩
        · simp
        have := List.length_pos_iff_exists_mem.mpr ⟨z,hz⟩
        cases r <;> simp
        omega
      omega
    omega

theorem cap (r : Bool) (l n : ℕ) : (Q r l n).natDegree ≤ n - (l+r.toNat+1) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [Q,finsetSum_coeff]
  refine sum_eq_zero ?_
  intro w h
  have g := score_bound r l [] w
  rw [List.length_nil,(info.mp (belongs.mp h)).1] at g
  rw [coeff_X_pow,ite_eq_right]
  unfold score
  omega

theorem tiny (h : n ≤ l+r.toNat+1) : Q r l n = ↑(catalan n) := by
  unfold Q
  have e (w : Word) (hw : w ∈ family n) : (X:ℕ[X])^score r l w = 1 := by
    have g := score_bound r l [] w
    rw [List.length_nil,(info.mp (belongs.mp hw)).1] at g
    rw [score,show scan r l [] w=0 by omega,pow_zero]
  rw [sum_congr rfl e,sum_const,size,nsmul_eq_mul,mul_one]

def term (r : Bool) (l i j : ℕ) : ℕ[X] :=
  X^(if r=false ∧ l=0 ∧ 0<i then 1 else 0) * (Q false l i * Q r (l-(i+1)) j)

theorem recursion (r : Bool) (l n : ℕ) :
    Q r l (n+1) = ∑ i ∈ range (n+1), term r l i (n-i) := by
  rw [Q,convolution]
  apply sum_congr rfl
  intro i hi
  rw [term,Q,Q,sum_mul,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [split_score _ _ (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)))
    (belongs.mp hu) (belongs.mp hv),pow_add,pow_add]
  ring

end
end Quadrant
