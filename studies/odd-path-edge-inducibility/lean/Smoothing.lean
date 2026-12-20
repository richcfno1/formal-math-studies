import PathGraph

/-! Balancing an integer vector under a budget. The objective is the
sum of all products omitting one factor, plus r copies of the product. -/
namespace OddPaths
open Finset
namespace Smooth

variable {r t : ℕ}
abbrev Vec (r : ℕ) := Fin r → ℕ
def term (x : Vec r) (i : Fin r) := (x i+1) * ∏ a ∈ univ.erase i, x a
def value (x : Vec r) := ∑ i, term x i
def excess (x : Vec r) (t : ℕ) := ∑ i, (x i-t)

theorem sum_split {i j : Fin r} (e : i ≠ j) (f : Vec r) :
    ∑ x, f x = (f i + f j) + ∑ x ∈ (univ.erase i).erase j, f x := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨e.symm,mem_univ j⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem term_split {i j : Fin r} (e : i ≠ j) (f : Vec r) :
    term f i + term f j =
      (2*f i*f j + (f i+f j)) * ∏ x ∈ (univ.erase i).erase j, f x := by
  rw [term,term,← mul_prod_erase _ _ (mem_erase.mpr ⟨e.symm,mem_univ j⟩),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨e,mem_univ i⟩),
    erase_right_comm (a := j) (b := i)]
  ring

theorem prod_step {i j : Fin r} (e : i ≠ j) (x y : Vec r)
    (outside : ∀ a, a ≠ i → a ≠ j → y a = x a) (p : x i*x j ≤ y i*y j)
    (s : Finset (Fin r)) (si : i ∈ s) (sj : j ∈ s) :
    (∏ a ∈ s, x a) ≤ ∏ a ∈ s, y a := by
  have o : (∏ a ∈ (s.erase i).erase j, y a) = ∏ a ∈ (s.erase i).erase j, x a := by
    apply prod_congr rfl
    exact fun a t => outside a (mem_erase.mp (mem_erase.mp t).2).1 (mem_erase.mp t).1
  have m : j ∈ s.erase i := mem_erase.mpr ⟨e.symm,sj⟩
  rw [← mul_prod_erase _ x si,← mul_prod_erase _ y si,← mul_prod_erase _ x m,
    ← mul_prod_erase _ y m, o,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ p

theorem improve {i j : Fin r} (e : i ≠ j) (x y : Vec r)
    (pos : ∀ a, 0 < x a) (outside : ∀ a, a ≠ i → a ≠ j → y a = x a)
    (s : x i+x j = y i+y j) (p : x i*x j < y i*y j) :
    value x < value y := by
  rw [value,value,sum_split e (term x),sum_split e (term y),term_split e,term_split e]
  apply add_lt_add_of_lt_of_le
  · have o : (∏ a ∈ (univ.erase i).erase j, y a) = ∏ a ∈ (univ.erase i).erase j, x a := by
      apply prod_congr rfl
      exact fun a t => outside a (mem_erase.mp (mem_erase.mp t).2).1 (mem_erase.mp t).1
    rw [o,s,mul_assoc 2,mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (prod_pos fun a _ => pos a)
  · apply sum_le_sum
    intro a z
    have ai := (mem_erase.mp (mem_erase.mp z).2).1
    have aj := (mem_erase.mp z).1
    rw [term,term,outside a ai aj]
    exact Nat.mul_le_mul_left _ (prod_step e x y outside p.le (univ.erase a)
      (mem_erase.mpr ⟨ai.symm,mem_univ _⟩) (mem_erase.mpr ⟨aj.symm,mem_univ _⟩))

theorem move (x : Vec r) (pos : ∀ i, 0 < x i) {i j : Fin r} (hi : t < x i) (lo : x j < t) :
    ∃ y : Vec r, (∀ a, 0 < y a) ∧ (∑ a, y a) = (∑ a, x a) ∧
      excess y t < excess x t ∧ value x < value y := by
  have n : i ≠ j := by intro h; subst j; omega
  let y : Vec r := fun a => if a=i then x i-1 else if a=j then x j+1 else x a
  have yi : y i = x i-1 := by simp [y]
  have yj : y j = x j+1 := by simp [y,n.symm]
  have eq (a : Fin r) (p : a≠i) (q : a≠j) : y a=x a := by simp [y,p,q]
  have o (f : ℕ → ℕ) : (∑ a ∈ (univ.erase i).erase j, f (y a)) =
      ∑ a ∈ (univ.erase i).erase j, f (x a) := by
    apply sum_congr rfl
    exact fun a z => congrArg f (eq a (mem_erase.mp (mem_erase.mp z).2).1 (mem_erase.mp z).1)
  have s : x i+x j = y i+y j := by omega
  refine ⟨y,?_,?_,?_,improve n x y pos eq s ?_⟩
  · intro a
    by_cases p : a=i
    · rw [p,yi];omega
    by_cases q : a=j
    · rw [q,yj];omega
    rw [eq a p q]; exact pos _
  · rw [sum_split n y,sum_split n x,s]; exact congrArg (_ + ·) (o id)
  · rw [excess,excess,sum_split n (fun i => y i-t),sum_split n (fun i => x i-t),
      o (fun u => u-t)]
    omega
  · have z : x i = y i+1 := by omega
    rw [z,yj]; nlinarith

theorem coordinate (x : Vec r) (h : ∀ i, x i ≤ t) (i : Fin r) :
    term x i ≤ (t+1)*t^(r-1) := by
  apply Nat.mul_le_mul (Nat.add_le_add_right (h i) 1)
  calc
    _ ≤ ∏ _ ∈ univ.erase i, t := prod_le_prod fun a _ => h a
    _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem maximum (x : Vec r) (pos : ∀ i, 0<x i) (b : (∑ i, x i) ≤ r*t) :
    value x ≤ r*(t+1)*t^(r-1) := by
  by_cases h : ∀ i, x i ≤ t
  · calc
      _ ≤ ∑ _ : Fin r, (t+1)*t^(r-1) := sum_le_sum fun i _ => coordinate x h i
      _ = _ := by simp [mul_assoc]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have m : ∃ j, x j<t := by
    by_contra! q
    have f : (∑ _ : Fin r, t) < ∑ i, x i := sum_lt_sum (fun j _ => q j) ⟨i,mem_univ _,hi⟩
    simp at f
    omega
  obtain ⟨j,hj⟩ := m
  obtain ⟨y,p,c,d,v⟩ := move x pos hi hj
  exact v.le.trans (maximum y p (c.le.trans b))
termination_by excess x t
decreasing_by exact d

end Smooth
end OddPaths
