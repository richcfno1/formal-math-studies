import Exchange

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def S (I : Finset (Fin n)) (w : Word n) := ∑ i ∈ I, sign (w i)

def piv (I : Finset (Fin n)) (w : Word n) :=
  ∑ i ∈ I, flag (¬ Normal (flip i w))

theorem piv_nonneg (I : Finset (Fin n)) (w : Word n) : 0 ≤ piv I w :=
  sum_nonneg fun _ _ => flag_nonneg _

theorem flip_step {j : Fin n} {w : Word n} (hj : w j = false) :
    Step j w (flip j w) :=
  ⟨fun i hi => by simp [flip,hi],by simp [digit,hj]⟩

theorem flip_norm {L : ℕ} (hL : L+L ≤ n) {i : Fin n} (hi : i ∈ tail n L)
    {w : Word n} (hw : w i = true) (g : Normal w) : Normal (flip i w) := by
  apply normal_down hL i hi _ _ _ g
  exact ⟨fun j hj => by simp [flip,hj],by simp [digit,hw,flip]⟩

theorem pivot_id {L : ℕ} (hL : L+L ≤ n) {i : Fin n} (hi : i ∈ tail n L) :
    avg (fun w => flag (Normal w) * flag (¬ Normal (flip i w))) =
      avg (fun w => flag (Normal w) * -sign (w i)) := by
  let f := fun w => flag (Normal w) * flag (¬ Normal (flip i w))
  let g := fun w => flag (Normal w) * -sign (w i)
  have h (w : Word n) : f w + f (flip i w) = g w + g (flip i w) := by
    have e : flip i w i = !(w i) := by simp [flip]
    unfold f g
    rw [flip_inv i w,e]
    cases hj : w i
    · have h := normal_down hL i hi _ _ (flip_step hj)
      by_cases hn : Normal (flip i w)
      · simp [flag,hn,h hn,sign]
      by_cases hw : Normal w <;> simp [flag,hw,hn,sign]
    · by_cases hw : Normal w
      · simp [flag,hw,flip_norm hL hi hj hw,sign]
      by_cases hn : Normal (flip i w) <;> simp [flag,hw,hn,sign]
  have e := avg_eq h
  rw [avg_add,avg_add,avg_inv f (flip_inv i),avg_inv g (flip_inv i)] at e
  change avg f = avg g
  linarith

theorem pivot_mean {L : ℕ} (hL : L+L ≤ n) :
    avg (fun w => flag (Normal w) * piv (tail n L) w) =
      avg (fun w => flag (Normal w) * -S (tail n L) w) := by
  unfold piv S
  simp_rw [← sum_neg_distrib,mul_sum]
  rw [avg_sum _ (fun i w => flag (Normal w) * flag (¬ Normal (flip i w))),
      avg_sum _ (fun i w => flag (Normal w) * -sign (w i))]
  exact sum_congr rfl fun _ hi => pivot_id hL hi

def Long (L : ℕ) (w : Word n) : Prop :=
  Normal w ∧ ∃ k : ℕ, L ≤ k ∧ k+k ≤ n ∧ ones w (n-k) k = ones w 0 k

theorem pivotal {L : ℕ} {w : Word n} (g : Long L w)
    {i : Fin n} (hi : i ∈ tail n L) (hw : w i = false) : ¬ Normal (flip i w) := by
  obtain ⟨_,k,hk,hn,eq⟩ := g
  rw [tail,mem_seg] at hi
  have lt := step_strict (flip_step hw) (by simp [digit,flip,hw])
    (s := n-k) (k := k) (by rw [mem_seg]; omega)
  intro e
  have bad := e (n-k) k (by omega)
  rw [← first_fixed (flip_step hw) (by omega)] at bad
  omega

theorem long_point {L : ℕ} (hL : L+L ≤ n) (w : Word n) :
    (L : ℝ) * flag (Long L w) ≤ 2 * (flag (Normal w) * piv (tail n L) w) +
      flag (Long L w) * S (tail n L) w := by
  by_cases h : Long L w
  · rw [flag_true h,flag_true h.1,mul_one,one_mul,one_mul]
    calc
      _ = ∑ _i ∈ tail n L, (1 : ℝ) := by simp [tail,seg_card (s := n-L) (k := L) (by omega : n-L+L ≤ n)]
      _ ≤ _ := by
        unfold piv S
        rw [mul_sum,← sum_add_distrib]
        apply sum_le_sum
        intro i hi
        cases e : w i
        · rw [flag_true (pivotal h hi e)]
          norm_num [sign]
        · have := flag_nonneg (¬ Normal (flip i w))
          simp [sign,this]
  rw [flag_false h,mul_zero,zero_mul,add_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg (flag_nonneg _) (piv_nonneg _ _))

end
end PN
