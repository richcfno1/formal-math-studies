import Expansion

open Finset MvPolynomial
namespace Fried

variable {n m i : ℕ} {a : Vec}

theorem formula_step (ih : ∀ b, shape n m b →
    C n m b * cost n b = m.factorial * mass n b)
    (h : shape n (m+1) a) :
    C n (m+1) a * cost n a = (m+1).factorial * mass n a := by
  rw [recurrence,sum_mul,Nat.factorial_succ,mul_comm (m+1),mul_assoc,← all_cuts h,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases hi' : a i=0
  · simp [hi']
  have hc := cost_bump (lower a i) hin
  have hq : lower a i i+1=a i := by simp [lowered];omega
  rw [restore hi',hq] at hc
  rw [ite_eq_left hi',hc,← cut_lower hi',← mul_assoc,mul_comm _ (a i),mul_assoc,
    ih _ (shape_lower h hin hi')]
  ring

theorem first_column {n : ℕ}
    (ih : ∀ b, shape n 1 b → C n 1 b * cost n b = (1:ℕ).factorial * mass n b)
    (h : shape (n+1) 0 a) :
    C (n+1) 0 a * cost (n+1) a = (0:ℕ).factorial * mass (n+1) a := by
  rw [advance,mass_step]
  obtain ⟨hz,he⟩ := h
  rw [pre_step] at he
  by_cases hl : a (n+1) = 0
  · have h' : shape n 1 a := by
      refine ⟨?_,by omega⟩
      intro j hj
      by_cases hh : j=n+1
      · rwa [hh]
      exact hz j (by omega)
    have hu : slot a n=1 := by unfold slot; omega
    have hh : cost (n+1) a = cost n a := by
      unfold cost
      rw [prod_range_succ,hl,Nat.factorial_zero,mul_one]
    rw [hu,hh,ih _ h']; simp
  have hc : C n 1 a=0 := by
    by_contra! hc
    exact hl ((support n 1 a (Nat.pos_of_ne_zero hc)).1 _ (by omega))
  have hu : slot a n=0 := by unfold slot; omega
  simp [hu,hc]

/-- Closed formula for every coefficient of the augmented polynomial. -/
theorem formula (n m : ℕ) (a : Vec) (h : shape n m a) :
    C n m a * cost n a = m.factorial * mass n a := by
  induction n generalizing m a with
  | zero =>
    induction m generalizing a with
    | zero =>
      obtain ⟨hz,he⟩ := h
      have ha : a=0 := by
        apply Finsupp.ext
        intro i
        cases i with
        | zero => simpa [pre_step,pre] using he
        | succ i => exact hz _ (by omega)
      subst a
      simp [C,P,mass,cost]
    | succ m ih => exact formula_step ih h
  | succ n ih =>
    induction m generalizing a with
    | zero => exact first_column (ih 1) h
    | succ m ih' => exact formula_step ih' h

def feasible (n m : ℕ) (a : Vec) :=
  shape n m a ∧ ∀ j < n, 0 < slot a j

theorem positive_iff (n m : ℕ) (a : Vec) :
    0 < C n m a ↔ feasible n m a := by
  constructor
  · intro h
    have hs := support n m a h
    refine ⟨hs,?_⟩
    intro i hi
    by_contra! hc
    have hz : mass n a=0 := prod_eq_zero (mem_range.mpr hi) (by omega : slot a i = 0)
    have hp := Nat.mul_pos h (cost_pos n a)
    rw [formula n m a hs,hz,mul_zero] at hp
    omega
  · rintro ⟨hs,h⟩
    have hp : 0 < mass n a := prod_pos (fun _ hi => h _ (mem_range.mp hi))
    have hh := Nat.mul_pos (Nat.factorial_pos m) hp
    rw [← formula n m a hs] at hh
    exact Nat.pos_of_mul_pos_right hh

theorem feasible_bump (h : feasible n m a) (hi : i ≤ n) :
    feasible n (m+1) (bump a i) := by
  refine ⟨shape_bump h.1 hi,?_⟩
  intro j hj
  have hl := h.2 j hj
  rw [slot_bump hl]
  omega

theorem zero_best : best 0 0 0 := by
  intro b
  simp [C,P,coeff_one]
  split <;> omega

theorem base_feasible : feasible 0 0 0 := by
  simp [feasible,shape,pre]

end Fried
