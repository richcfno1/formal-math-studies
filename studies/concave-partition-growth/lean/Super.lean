import Limits

noncomputable section
namespace ConeCount
open Finset


def Super (n : ℕ) := {p : Part n // ∀ i j k : ℕ, i < j → j < k →
  p.1 j * (k-i) ≤ p.1 i * (k-j) + p.1 k * (j-i)}

def sc (n : ℕ) := Nat.card (Super n)

instance (n : ℕ) : Finite (Super n) := by unfold Super; infer_instance

def diff (f : ℕ → ℕ) (i : ℕ) := f i - f (i+1)

variable {n : ℕ}

theorem diff_anti (p : Super n) : Antitone (diff p.1.1) := by
  apply antitone_nat_of_succ_le
  intro i
  have u := p.2 i (i+1) (i+2) (by omega) (by omega)
  rw [show i+2-i=2 by omega,show i+2-(i+1)=1 by omega,show i+1-i=1 by omega] at u
  unfold diff
  change p.1.1 (i+1)-p.1.1 (i+2) ≤ _
  omega

theorem diff_inj {f g : ℕ → ℕ} (a : Antitone f) (b : Antitone g)
    (u : ∀ i, n ≤ i → f i = 0) (v : ∀ i, n ≤ i → g i = 0)
    (h : ∀ i < n, diff f i = diff g i) : f = g := by
  funext i
  by_cases w : n ≤ i
  · rw [u i w,v i w]
  apply Nat.decreasingInduction' (m := i) (n := n) (motive := fun j => f j = g j)
  · intro j t _ e
    have q := h j t
    unfold diff at q
    have aa : f (j+1) ≤ f j := a (Nat.le_succ j)
    have bb : g (j+1) ≤ g j := b (Nat.le_succ j)
    omega
  · omega
  rw [u n le_rfl,v n le_rfl]

def jumps (p : Super n) (i : Fin n) : Fin (n+1) :=
  ⟨diff (diff p.1.1) i, Nat.lt_succ_of_le (by
    unfold diff
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (bounded p.1 _)))⟩

theorem jumps_inj (n : ℕ) : Function.Injective (jumps (n := n)) := by
  intro p q e
  have b (p : Super n) (i : ℕ) (hi : n ≤ i) : diff p.1.1 i = 0 := by
    simp [diff,p.1.2.2.1 i hi]
  have t : diff p.1.1 = diff q.1.1 := diff_inj (diff_anti p) (diff_anti q) (b p) (b q)
    (fun i hi => congrArg Fin.val (congrFun e ⟨i,hi⟩))
  exact Subtype.ext (Subtype.ext (diff_inj p.1.2.1.1 q.1.2.1.1 p.1.2.2.1 q.1.2.2.1
    (fun i _ => congrFun t i)))

theorem partial_sum (f v : ℕ → ℕ) (a : Antitone f) (h : Monotone v) (w : v 0 = 0) (n : ℕ) :
    (∑ i ∈ range n, v (i+1) * diff f i) + v n * f n =
      ∑ i ∈ range n, (v (i+1)-v i) * f i := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,← ih]
    have t : v (n+1)*diff f n + v (n+1)*f (n+1)=v (n+1)*f n := by
      rw [← mul_add,diff,Nat.sub_add_cancel (a (Nat.le_succ _))]
    have e : (v (n+1)-v n)*f n + v n*f n=v (n+1)*f n := by
      rw [← add_mul,Nat.sub_add_cancel (h (Nat.le_succ _))]
    omega

theorem jump_weight (p : Super n) :
    ∑ i : Fin n, (i.val+1)^2 * (jumps p i).val ≤ 2*n := by
  have a := partial_sum p.1.1 id p.1.2.1.1 monotone_id rfl n
  simp only [id,Nat.add_sub_cancel_left,one_mul,p.1.2.2.1 n le_rfl,mul_zero,add_zero,
    p.1.2.2.2] at a
  have h := partial_sum (diff p.1.1) (fun i => i^2) (diff_anti p) (by intro x y u; exact Nat.pow_le_pow_left u 2) rfl n
  change ∑ i : Fin n, (i.val+1)^2 * diff (diff p.1.1) i.val ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)^2 * diff (diff p.1.1) i)]
  apply le_trans (Nat.le_add_right _ _ |>.trans h.le)
  calc
    _ ≤ ∑ i ∈ range n, 2*((i+1) * diff p.1.1 i) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [← mul_assoc]
      apply Nat.mul_le_mul_right
      have : (i+1)^2=i^2+2*i+1 := by ring
      omega
    _ = _ := by rw [← mul_sum,a]

end ConeCount
