import Polynomial

open Finset MvPolynomial
namespace Fried

variable {n m i j : ℕ} {a : Vec}

theorem support (n m : ℕ) (a : Vec) (h : 0 < C n m a) : shape n m a := by
  induction n generalizing m a with
  | zero =>
    induction m generalizing a with
    | zero =>
      simp [C,P,coeff_one] at h
      have ha : a=0 := by split at h <;> first | assumption | omega
      subst a
      simp [shape,pre]
    | succ m ih =>
      rw [recurrence] at h
      rw [sum_range_succ,sum_range_zero,zero_add] at h
      split at h
      next hi =>
        have hh := shape_bump (ih _ h) (le_refl 0)
        rwa [restore hi] at hh
      omega
  | succ n ih =>
    induction m generalizing a with
    | zero =>
      rw [advance] at h
      obtain ⟨hz,he⟩ := ih 1 a h
      refine ⟨fun i hi => hz i (by omega),?_⟩
      rw [pre_step,he,hz _ (by omega)]
    | succ m ih' =>
      rw [recurrence] at h
      obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
      split at hp
      next hi' =>
        have hh := shape_bump (ih' _ (Nat.pos_of_ne_zero hp))
          (Nat.le_of_lt_succ (mem_range.mp hi))
        rwa [restore hi'] at hh
      contradiction

def cut (n i : ℕ) (a : Vec) :=
  ∏ j ∈ range n, (slot a j - if i ≤ j then 1 else 0)

theorem cut_lower (h : a i ≠ 0) (n : ℕ) : mass n (lower a i)=cut n i a :=
  prod_congr rfl (by intro j _; exact slot_lower h j)

theorem mass_step (n : ℕ) (a : Vec) : mass (n+1) a = mass n a * slot a n :=
  prod_range_succ ..

theorem cut_last (n : ℕ) (a : Vec) : cut n n a = mass n a := by
  refine prod_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  simp [not_le.mpr hj]

theorem cut_step (h : i ≤ n) (a : Vec) :
    cut (n+1) i a = cut n i a * (slot a n - 1) := by
  unfold cut
  rw [prod_range_succ,ite_eq_left h]

theorem mass_vanish (n : ℕ) (a : Vec) (h : pre a n < n) : mass n a = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [mass_step,slot,Nat.sub_eq_zero_of_le (by omega),mul_zero]

theorem telescope (n : ℕ) (a : Vec) :
    ∑ i ∈ range n, a i * cut n i a = (pre a n-n) * mass n a := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [sum_range_succ,cut_step le_rfl,cut_last]
    have ht : ∑ i ∈ range n, a i * cut (n+1) i a =
        (∑ i ∈ range n, a i * cut n i a) * (slot a n-1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [cut_step (mem_range.mp hi).le,mul_assoc]
    rw [ht,ih,mass_step,slot,pre_step]
    by_cases h : pre a n < n
    · simp [mass_vanish n a h]
    have he : pre a n + a n - n = pre a n - n + a n := by omega
    have hf : pre a n + a n - (n+1) = pre a n - n + a n - 1 := by omega
    rw [hf,he]
    ring

theorem all_cuts (h : shape n (m+1) a) :
    ∑ i ∈ range (n+1), a i * cut n i a = (m+1)*mass n a := by
  rw [sum_range_succ,telescope,cut_last,← add_mul]
  by_cases h' : pre a n < n
  · simp [mass_vanish n a h']
  have he := h.2
  rw [pre_step] at he
  congr 1
  omega

end Fried
