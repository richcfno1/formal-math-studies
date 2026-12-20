import Budget

noncomputable section
namespace Cera
open Finset Filter Topology

def mark (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem mark_yes {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]

theorem mark_no {P : Prop} (h : ¬P) : mark P = 0 := by simp [mark,h]

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark;split <;> norm_num

theorem mark_le_one (P : Prop) : mark P ≤ 1 := by unfold mark;split <;> norm_num

theorem mark_union {P Q R : Prop} (h : P → Q ∨ R) : mark P ≤ mark Q + mark R := by
  by_cases hp : P
  · rw [mark_yes hp]
    rcases h hp with hq|hr
    · rw [mark_yes hq]
      exact le_add_of_nonneg_right (mark_nonneg _)
    · rw [mark_yes hr]
      exact le_add_of_nonneg_left (mark_nonneg _)
  · rw [mark_no hp]
    exact add_nonneg (mark_nonneg _) (mark_nonneg _)

theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_yes hp,mark_yes (h hp)]
  · rw [mark_no hp];exact mark_nonneg _

theorem blocks (f : ℕ → ℝ) (a d : ℕ) :
    ∑ n ∈ range (a*d), f n = ∑ r ∈ range a, ∑ n ∈ range d, f (r*d+n) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

variable {D : ℕ → ℕ} {i j k n r d a : ℕ}

def misses (D : ℕ → ℕ) (i j n : ℕ) :=
  mark ((∑ k ∈ Ico i (j+1), hit (D k) n) = 0)

theorem misses_period (hD : ∀ i j, i ≤ j → D i ∣ D j) (i j r n : ℕ) :
    misses D i j (r*D j+n) = misses D i j n := by
  unfold misses
  have he (k : ℕ) (hk : k ∈ Ico i (j+1)) :
      hit (D k) (r*D j+n) = hit (D k) n := by
    have h₁ := hD k j (Nat.le_of_lt_succ (mem_Ico.mp hk).2)
    have h₂ : (r*D j + n) % D k = n % D k := by
      rw [← Nat.mod_mod_of_dvd _ h₁,add_comm,Nat.add_mul_mod_self_right,
        Nat.mod_mod_of_dvd _ h₁]
    rw [hit,hit,h₂]
  rw [sum_congr rfl he]

theorem misses_mono (h : j ≤ k) (i n : ℕ) :
    misses D i k n ≤ misses D i j n := by
  apply mark_mono
  intro h₀
  refine Nat.eq_zero_of_le_zero (le_trans (sum_le_sum_of_subset ?_) h₀.le)
  intro l hl
  rw [mem_Ico] at hl ⊢
  omega

theorem hit_block (hd : 0 < d) (hn : n < d)
    (h₁ : a ≤ 2*r) (h₂ : r+1 < a) :
    hit (a*d) (r*d+n) = 1 := by
  have h₃ : r*d + n + 1 < a*d := by
    have h₄ := Nat.mul_lt_mul_of_pos_right h₂ hd
    rw [add_mul,one_mul] at h₄
    omega
  have h₄ : a*d ≤ 2*(r*d) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ h₁
  rw [hit,Nat.mod_eq_of_lt (by omega),ite_eq_left ⟨by omega,h₃⟩]

theorem hit_kills (h : i ≤ j) (h₁ : hit (D j) n = 1) : misses D i j n = 0 := by
  apply mark_no
  have h₂ : 0 < ∑ k ∈ Ico i (j+1), hit (D k) n := by
    have h₃ := single_le_sum (f:=fun k => hit (D k) n)
      (fun k _ => Nat.zero_le _) (show j ∈ Ico i (j+1) from mem_Ico.mpr ⟨h,by omega⟩)
    exact lt_of_lt_of_le (by rw [h₁];omega) h₃
  exact h₂.ne'

theorem last_blocks {f : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) (ha : 8 ≤ a)
    (hf : ∀ r, f r ≤ x) (hz : ∀ r, a ≤ 2*r → r+1 < a → f r = 0) :
    ∑ r ∈ range a, f r ≤ (3/4:ℝ)*a*x := by
  let b := (a+1)/2
  have h : b ≤ a-1 := by unfold b;omega
  have h₁ : ∑ r ∈ range b, f r ≤ b*x := by
    simpa only [card_range,nsmul_eq_mul] using
      (sum_le_card_nsmul (range b) f x (fun r _ => hf r))
  have h₂ : ∑ r ∈ Ico b (a-1), f r = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [mem_Ico] at hr
    unfold b at hr
    exact hz r (by omega) (by omega)
  have h₃ : ∑ r ∈ range a, f r = ∑ r ∈ range (a-1), f r + f (a-1) := by
    have he := sum_range_succ f (a-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at he
  have h₄ : 4*(b+1) ≤ 3*a := by unfold b;omega
  have h₅ : (4:ℝ)*(b+1) ≤ 3*a := by exact_mod_cast h₄
  rw [h₃,← sum_range_add_sum_Ico f h,h₂]
  linarith only [h₁,hf (a-1),mul_le_mul_of_nonneg_right h₅ hx]

end Cera
