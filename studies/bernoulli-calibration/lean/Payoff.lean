import Optimal

/-! Exact replication, convex payoffs and quantitative control of all
bounded tests by one strongly convex payoff. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}
variable {f g : VectorR} {κ : ℝ}

def slope (f : VectorR) (j : ℕ) := f (j+1) - f j
def coef (f : VectorR) : VectorR
  | 0 => slope f 0
  | j+1 => slope f (j+1) - slope f j

def Strong (n : ℕ) (f : VectorR) (κ : ℝ) :=
  ∀ j, j+2 ≤ n → κ ≤ coef f (j+1)

def payoff (P : Expect) (f : VectorR) := P (fun S => f S.card)

theorem hinge_up (k j : ℕ) :
    hinge (k+1) j - hinge k j = if j ≤ k then 1 else 0 := by
  unfold hinge
  push_cast
  split
  next h =>
    have h' : (j:ℝ) ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]; ring
  next h =>
    have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast lt_of_not_ge h
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]; ring

theorem coef_sum (f : VectorR) (k : ℕ) : ∑ j ∈ range (k+1), coef f j = slope f k := by
  rw [sum_range_succ']
  simp only [coef,sum_range_sub,sub_add_cancel]

theorem replicate (f : VectorR) {k : ℕ} (hk : k ≤ n) :
    f k = f 0 + value n (coef f) (hinge k) := by
  induction k with
  | zero =>
    have he (i : ℕ) := hinge_end (Nat.zero_le i)
    simp [value,he]
  | succ k ih =>
    have he : value n (coef f) (hinge (k+1)) - value n (coef f) (hinge k) = slope f k := by
      rw [value,value,← sum_sub_distrib,← coef_sum]
      simp only [← mul_sub,hinge_up]
      calc
        _ = ∑ j ∈ range (k+1), coef f j * (if j ≤ k then 1 else 0) := by
          symm
          apply sum_subset (range_mono hk)
          intro j _ hj
          simp [mem_range] at hj
          simp [show ¬ j ≤ k by omega]
        _ = _ := sum_congr rfl fun _ hj => by
          rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj)),mul_one]
    unfold slope at he
    linarith [ih (by omega)]

theorem Law.replicate (h : Law A P) (f : VectorR) (hn : A.card ≤ n) :
    payoff P f = f 0 + value n (coef f) (calls P) := by
  calc
    _ = P (fun S => f 0 + ∑ j ∈ range n, coef f j * hinge S.card j) :=
      h.congr (fun _ hs => Risk.replicate f ((card_le_card hs).trans hn))
    _ = _ := by
      rw [h.add,h.const,h.sum (range n) (fun j S => coef f j * hinge S.card j)]
      exact congrArg (f 0 + ·) (sum_congr rfl (fun _ _ => h.mul _ _))

theorem Law.convex_le (h : Law A P) (h' : Law A Q)
    (he : calls P 0 = calls Q 0) (hc : calls P ≤ calls Q)
    (hg : Strong A.card g 0) : payoff P g ≤ payoff Q g := by
  rw [h.replicate g le_rfl,h'.replicate g le_rfl]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  cases j with
  | zero => rw [he]
  | succ j => exact mul_le_mul_of_nonneg_left (hc _) (hg j (mem_range.mp hj))

theorem hinge_convex (n i : ℕ) : Strong n (fun k => hinge k i) 0 := by
  intro j _
  simp only [coef,slope,hinge_up]
  split_ifs <;> norm_num
  omega

theorem order_iff (h : Law A P) (h' : Law A Q) (he : calls P 0 = calls Q 0) :
    calls P ≤ calls Q ↔ ∀ g, Strong A.card g 0 → payoff P g ≤ payoff Q g :=
  ⟨fun hc _ hg => h.convex_le h' he hc hg,
    fun hh j => hh _ (hinge_convex _ j)⟩

theorem stability (h : Law A P) (h' : Law A Q)
    (he : calls P 0 = calls Q 0) (hc : calls P ≤ calls Q)
    (hk : 0 ≤ κ) (hg : Strong A.card g κ) (hf : ∀ j ≤ A.card, 0 ≤ f j ∧ f j ≤ 1) :
    κ * (payoff P f - payoff Q f) ≤ 2 * (payoff Q g - payoff P g) := by
  let z := fun j => 2*g j + κ*f j
  have hz : Strong A.card z 0 := by
    intro j hj
    have h₀ := mul_nonneg hk (hf j (by omega)).1
    have h₁ := mul_le_mul_of_nonneg_left (hf (j+1) (by omega)).2 hk
    have h₂ := mul_nonneg hk (hf (j+2) hj).1
    have h₃ := hg j hj
    simp only [coef,slope,z] at h₃ ⊢
    linarith
  have hx := h.convex_le h' he hc hz
  unfold payoff at *
  unfold z at hx
  rw [h.add,h.mul,h.mul,h'.add,h'.mul,h'.mul] at hx
  linarith

end Risk
