import Exchange

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem prob_not (A : Word n → Prop) : prob (fun w => ¬ A w) = 1 - prob A := by
  have e : avg (fun w => flag (¬ A w) + flag (A w)) = 1 := by
    refine Eq.trans ?_ (avg_const (n := n) 1)
    apply avg_eq
    intro w
    by_cases h : A w <;> simp [flag,h]
  rw [avg_add] at e
  exact eq_sub_of_add_eq e

theorem one_digit {s : ℕ} (h : s < n) (w : Word n) :
    ones w s 1 = digit (w ⟨s,h⟩) := by
  have e : seg n s 1 = {⟨s,h⟩} := by
    ext i
    simp only [mem_seg,mem_singleton,Fin.ext_iff]
    omega
  simp [ones,e]

theorem one_more {s k : ℕ} (h : s+1+k+k ≤ n) (t : ℕ) :
    1/2 * prob (n := n) (High (n-k) k t) ≤ prob (n := n) (High s (k+1) (t+1)) := by
  let j : Fin n := ⟨s,by omega⟩
  have d : Disjoint {j} (seg n (s+1) k) := by simp [j]
  have f : Depends {j} (fun w => w j = true) :=
    fun _ _ e => by simp [e j (by simp)]
  rw [← bit_half j,← exchange_prob h,← independent d f (high_dep n (s+1) k t)]
  apply prob_le
  rintro w ⟨hj,ht⟩
  unfold High at *
  rw [Nat.add_comm k 1,split,one_digit (s := s) (by omega)]
  have he : digit (w j) = 1 := by simp [digit,hj]
  change t+1 ≤ digit (w j) + _
  omega

def Low (k t b : ℕ) (w : Word n) : Prop :=
  ∀ j < b, ¬High (j*(k+1)) (k+1) (t+1) w

theorem low_dep (n k t b : ℕ) : Depends (seg n 0 (b*(k+1))) (Low k t b) := by
  intro x y h
  have e (j : ℕ) (hj : j < b) :=
    high_dep n (j*(k+1)) (k+1) (t+1) x y (by
      intro i hi
      rw [mem_seg] at hi
      apply h
      have := Nat.mul_le_mul_right (k+1) hj
      rw [Nat.succ_mul] at this
      rw [mem_seg]
      omega)
  exact ⟨fun f j hj h1 => f j hj ((e j hj).mpr h1),
    fun f j hj h1 => f j hj ((e j hj).mp h1)⟩

theorem low_prob {k b : ℕ} (h : b*(k+1)+k ≤ n) (t : ℕ) :
    prob (n := n) (Low k t b) ≤
      exp (-(b:ℝ) * (1/2 * prob (n := n) (High (n-k) k t))) := by
  induction b with
  | zero => simp [Low,prob,flag]
  | succ b ih =>
    rw [Nat.succ_mul] at h
    have step : Low (n := n) k t (b+1) =
        (fun w => Low k t b w ∧ ¬High (b*(k+1)) (k+1) (t+1) w) := by
      funext w
      simp only [Low,Nat.forall_lt_succ_right]
    have d : Disjoint (seg n 0 (b*(k+1))) (seg n (b*(k+1)) (k+1)) := by
      simp only [disjoint_left,mem_seg]
      intros
      omega
    have g : Depends (seg n (b*(k+1)) (k+1))
        (fun w => ¬ High (b*(k+1)) (k+1) (t+1) w) :=
      fun x y e => not_congr (high_dep _ _ _ _ x y e)
    rw [step,independent d (low_dep _ _ _ _) g,Nat.cast_succ,neg_add_rev,add_mul,exp_add,mul_comm (exp _)]
    refine mul_le_mul (ih (by omega)) ?_ (prob_nonneg _) (exp_pos _).le
    rw [prob_not]
    have v := one_more (n := n) (s := b*(k+1)) (k := k) (by omega) t
    exact le_trans (by linarith : _ ≤ -1 * (1/2 * prob (n := n) (High (n-k) k t)) + 1)
      (add_one_le_exp _)

end
end PN
