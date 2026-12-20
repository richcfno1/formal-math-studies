import Bound

open Finset
namespace GraphBell
noncomputable section

def delta (r : ℝ) (b : ℕ → ℝ) (n : ℕ) := b (n+1) - r * b n

theorem commute (r z : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    F z (delta r b) n = delta r (F z b) n := by
  simp only [F,delta,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show n+1+i.val = n+i.val+1 by omega]
  ring

theorem response {z : ℝ} (h : P z = 0) (r : ℝ) (n : ℕ) :
    F z (delta r a) n = (z-r) * F z a n := by
  rw [commute,delta,stepFilter h,sub_mul]

def Fit (n : ℕ) (s r E : ℝ) :=
  ∀ m, n ≤ m → m ≤ n + 8 → |a m - s*r^m| ≤ E

theorem near {n : ℕ} {s r E : ℝ} (hf : Fit n s r E) (i : Fin 8) :
    |delta r a (n+i.val)| ≤ (1+|r|)*E := by
  let j := n+i.val
  have h0 := hf j (by unfold j; omega) (by unfold j; omega)
  have h1 := hf (j+1) (by unfold j; omega) (by unfold j; omega)
  rw [show delta r a (n+i.val) = (a (j+1)-s*r^(j+1))-r*(a j - s*r^j) by
    unfold delta j; rw [pow_succ]; ring]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))

theorem resolution {n : ℕ} {s r E : ℝ} (hf : Fit n s r E) :
    rate^n / 6100 ≤ E := by
  obtain ⟨z,h,hl,hu,hd⟩ := separated r
  have he := (abs_nonneg _).trans (hf n le_rfl (by omega))
  have hp : 0 < 1 + |r| := by positivity
  have ht : (1+|r|)*(rate^n * (9/10)) ≤ (1+|r|)*(5490 * E) := by
    calc
      _ ≤ |z-r| * |F z a n| :=
        mul_le_mul hd (grows h hl n) (by unfold rate; positivity) (abs_nonneg _)
      _ = |F z (delta r a) n| := by rw [response h,abs_mul]
      _ ≤ 5490*((1+|r|)*E) := filterBound _ hu (by positivity) (near hf)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left ht hp]

theorem witness (n : ℕ) (s r : ℝ) :
    ∃ m, n ≤ m ∧ m ≤ n+8 ∧ rate^n / 6200 < |a m-s*r^m| := by
  by_contra! h
  have h0 : 0 < rate^n := by unfold rate; positivity
  have h1 := resolution (show Fit n s r (rate^n/6200) from h)
  linarith

theorem later {n : ℕ} (hn : 47 ≤ n) (s r : ℝ) : ¬Fit n s r (1/2) := by
  intro hf
  have h0 : 1/2 < rate^47 / 6100 := by norm_num [rate]
  have h1 := pow_le_pow_right₀ (show 1 ≤ rate by norm_num [rate]) hn
  linarith [resolution hf]

end
end GraphBell
