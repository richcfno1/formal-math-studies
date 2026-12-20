import Boxes

noncomputable section
namespace ConeCount
open Finset


def band (s i : ℕ) := primitive (16^i) (16^(s-i))
def pool (s : ℕ) := (range (s+1)).biUnion (band s)
def cross (e f : Edge) := min (e.1*f.2) (e.2*f.1)

variable {s i j n : ℕ} {e f : Edge}

theorem band_size (u : i ≤ s) :
    16^s ≤ 8*(band s i).card ∧ (band s i).card ≤ 16^s := by
  have t := primitive_size (16^i) (16^(s-i)) (by positivity)
  rw [← pow_add,Nat.add_sub_of_le u] at t
  exact t

theorem separated (h : i < j) (a : e ∈ band s i) (b : f ∈ band s j) : e.1 < f.1 := by
  have v := (mem_primitive.mp a).2.1
  have w := (mem_primitive.mp b).1
  have z : 16^i*16 ≤ (16:ℕ)^j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  omega

theorem disjoint (s : ℕ) : (↑(range (s+1)) : Set ℕ).PairwiseDisjoint (band s) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro e a b
  rcases ne.lt_or_gt with h|h
  · exact lt_irrefl _ (separated h a b)
  exact lt_irrefl _ (separated h b a)

theorem pool_size (s : ℕ) :
    (s+1)*16^s ≤ 8*(pool s).card ∧ (pool s).card ≤ (s+1)*16^s := by
  rw [pool,card_biUnion (disjoint s),mul_sum]
  have h (i : ℕ) (hi : i ∈ range (s+1)) := band_size (Nat.le_of_lt_succ (mem_range.mp hi))
  constructor
  · simpa using sum_le_sum (s := range (s+1)) (fun i hi => (h i hi).1)
  simpa using sum_le_sum (s := range (s+1)) (fun i hi => (h i hi).2)

theorem pool_good (h : e ∈ pool s) : Valid e ∧ Nat.Coprime e.1 e.2 := by
  obtain ⟨_,_,t⟩ := mem_biUnion.mp h
  obtain ⟨a,_,b,_,c⟩ := mem_primitive.mp t
  exact ⟨⟨by omega,b⟩,c⟩

theorem geometric (i : ℕ) : ∑ j ∈ range (i+1), 16^j ≤ 2*16^i := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [sum_range_succ,pow_succ]; omega

theorem scale_sum (h : i ≤ s) :
    ∑ j ∈ range (s+1), min (16^i*16^(s-j)) (16^(s-i)*16^j) ≤ (4:ℕ)*16^s := by
  let F (j : ℕ) := min (16^i*16^(s-j)) (16^(s-i)*16^j)
  have a : ∑ j ∈ range i, F j ≤ 2*16^s := by
    calc
      _ ≤ ∑ j ∈ range (i+1), 16^(s-i)*16^j := by
        apply le_trans (sum_le_sum (s := range i) (fun j _ => min_le_right _ _))
        exact sum_le_sum_of_subset (range_mono (by omega))
      _ ≤ _ := by
        rw [← mul_sum]
        apply (Nat.mul_le_mul_left _ (geometric i)).trans
        rw [mul_left_comm,← pow_add,Nat.sub_add_cancel h]
  have b : ∑ j ∈ range (s-i+1), F (i+j) ≤ 2*16^s := by
    calc
      _ ≤ ∑ j ∈ range (s-i+1), 16^i*16^(s-i-j) := by
        apply sum_le_sum
        intro j _
        unfold F
        rw [Nat.sub_sub]
        exact min_le_left _ _
      _ ≤ _ := by
        have z := sum_range_reflect (fun j => (16:ℕ)^j) (s-i+1)
        rw [Nat.add_sub_cancel] at z
        rw [← mul_sum,z]
        apply (Nat.mul_le_mul_left _ (geometric (s-i))).trans
        rw [mul_left_comm,← pow_add,Nat.add_sub_of_le h]
  change ∑ j ∈ range (s+1), F j ≤ _
  rw [show s+1=i+(s-i+1) by omega,sum_range_add]
  omega

theorem row_bound (h : e ∈ pool s) :
    ∑ f ∈ pool s, cross e f ≤ 4*16^s*16^s := by
  obtain ⟨i,hi,t⟩ := mem_biUnion.mp h
  obtain ⟨_,a,_,b,_⟩ := mem_primitive.mp t
  rw [pool,sum_biUnion (disjoint s)]
  apply le_trans _ (Nat.mul_le_mul_right (16^s) (scale_sum (Nat.le_of_lt_succ (mem_range.mp hi))))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have r := (band_size (Nat.le_of_lt_succ (mem_range.mp hj))).2
  have f (f : Edge) (hf : f ∈ band s j) :
      cross e f ≤ min (16^i*16^(s-j)) (16^(s-i)*16^j) := by
    obtain ⟨_,u,_,v,_⟩ := mem_primitive.mp hf
    exact min_le_min (Nat.mul_le_mul a v) (Nat.mul_le_mul b u)
  apply (sum_le_card_nsmul _ _ _ f).trans
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ r

end ConeCount
