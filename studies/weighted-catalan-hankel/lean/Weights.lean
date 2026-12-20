import Continuant

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Matrix

theorem scale_seed (a b w : R) (n : ℕ) :
    w^n * seed a b n = w * seed (w*a) (w^2*b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seed]
  | one => simp [seed]
  | more n ih0 ih1 =>
    rw [seed,seed]
    linear_combination (w*a)*ih1 + (w^2*b)*ih0

variable {K : Type*} [Field K] [CharZero K]

def weight (K : Type*) [Field K] (n j : ℕ) : K :=
  (j : K) / ↑(2*n-j) * ↑((2*n-j).choose (n-j))

theorem ratio {n j : ℕ} (h : j ≤ n) :
    ballot K (n+1) (j+1) = weight K (n+1) (j+1) := by
  rw [ballot,ite_eq_left h,weight,show 2*(n+1)-(j+1)=2*n-j+1 by omega,
    show n+1-(j+1)=n-j by omega]
  set m := 2*n-j
  rw [← Nat.choose_symm (show n-j ≤ m+1 by omega), show m+1-(n-j)=n+1 by omega]
  have e : ((m+1 : ℕ) : K) * ↑(m.choose n) = ↑((m+1).choose (n+1)) * ↑(n+1 : ℕ) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq m n
  have g : ↑(m.choose (n+1)) * ((m+1 : ℕ) : K) =
      ↑((m+1).choose (n+1)) * ↑(m+1-(n+1)) :=
    by exact_mod_cast Nat.choose_mul_succ_eq m (n+1)
  have r : ((m+1-(n+1) : ℕ) : K) + (j : K) = (n : K) := by
    exact_mod_cast (show m+1-(n+1)+j=n by omega)
  have p : ((m+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [div_mul_eq_mul_div,eq_div_iff p]
  push_cast at e g r ⊢
  linear_combination e - g - (↑((m+1).choose (n+1)) : K) * r

def literal (w : K) (f : ℕ → K) (n : ℕ) :=
  ∑ s ∈ range n, weight K n (s+1) * w^(s+1) * f (s+1)

theorem weight_bridge (w : K) (f : ℕ → K) (h : f 0 = 0) (n : ℕ) :
    literal w f n = transform (fun j => w^j * f j) n := by
  unfold transform literal
  rw [sum_range_succ']
  simp only [h,mul_zero,add_zero]
  apply sum_congr rfl
  intro s hs
  cases n with
  | zero => simp at hs
  | succ n =>
    rw [ratio (Nat.le_of_lt_succ (mem_range.mp hs)),mul_assoc]

theorem literal_seed (a b w : K) (n : ℕ) :
    literal w (seed a b) n = w * transform (seed (w*a) (w^2*b)) n := by
  rw [weight_bridge w _ (by rw [seed])]
  unfold transform
  rw [mul_sum]
  apply sum_congr rfl
  intros
  simp only [scale_seed]
  ring

theorem weighted_det (a b w : K) (n : ℕ) :
    (hankel (literal w (seed a b)) (n+1)).det =
      -(w^(n+1) * U (2+w^2*b) n) := by
  have e : hankel (literal w (seed a b)) (n+1) =
      w • hankel (transform (seed (w*a) (w^2*b))) (n+1) := by
    ext i j
    exact literal_seed a b w _
  rw [e,det_smul,moment_det,Fintype.card_fin,mul_neg]

end CatalanHankel
