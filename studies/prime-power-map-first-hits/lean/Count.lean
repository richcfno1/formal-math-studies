import Orbit
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open Finset
open scoped Classical
namespace PrimeMap

def count (f : ℕ → Prop) (n : ℕ) := #{i ∈ Ico 1 (n+1) | f i}
def A := count landmark
def H (v : ℕ → Prop) := count (fun i => v (W i))
def F := H (2 ≤ ·)
def G (w : ℕ) := H (· = w)

variable {n k b t w : ℕ}

theorem count_zero (f : ℕ → Prop) : count f 0 = 0 := by simp [count]

theorem count_mono (f : ℕ → Prop) : Monotone (count f) := by
  intro a b h
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico (le_refl _) (by omega)))

theorem count_sum (f : ℕ → Prop) (n : ℕ) :
    count f n = ∑ i ∈ Ico 1 (n+1), if f i then 1 else 0 := by simp [count,sum_boole]

theorem count_succ (f : ℕ → Prop) (n : ℕ) :
    count f (n+1) = count f n + if f (n+1) then 1 else 0 := by
  rw [count_sum,count_sum,sum_Ico_succ_top (by omega)]

theorem count_tail (f : ℕ → Prop) (n t : ℕ) :
    count f (n+t) = count f n + ∑ i ∈ Ico 1 (t+1), if f (n+i) then 1 else 0 := by
  rw [count_sum,count_sum,sum_Ico_add (fun j => if f j then 1 else (0:ℕ))]
  rw [add_comm 1 n,show t+1+n=n+t+1 by omega]
  exact (sum_Ico_consecutive (fun j => if f j then 1 else (0:ℕ)) (show 1 ≤ n+1 by omega)
    (show n+1 ≤ n+t+1 by omega)).symm

def Last (b t : ℕ) := landmark (b+1) ∧ ∀ i, b+1 < i → i ≤ b+1+t → ¬landmark i

theorem last_exists (hn : 0 < n) : ∃ b t, n = b+1+t ∧ Last b t := by
  have u := q_ge hn
  have v := q_le n
  refine ⟨q n-1,n-q n,by omega,?_⟩
  unfold Last
  rw [Nat.sub_add_cancel u,Nat.add_sub_of_le v]
  exact ⟨q_landmark hn,fun _ => above⟩

theorem Last.copy (e : Last b t) (v : ℕ → Prop) :
    H v (b+1+t) = H v b + (if v (b+1) then 1 else 0) + H v t := by
  unfold H
  rw [count_tail,count_succ,W_fix e.1,count_sum _ t]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,c⟩ := mem_Ico.mp hi
  rw [W_copy e.1 a (fun j u w => e.2 j u (by omega))]

theorem Last.inc (e : Last b t) : A (b+1+t) = A b + 1 := by
  unfold A
  rw [count_tail,count_succ,ite_eq_left e.1]
  suffices ∑ i ∈ Ico 1 (t+1), (if landmark (b+1+i) then 1 else (0:ℕ)) = 0 by
    rw [this,add_zero]
  apply sum_eq_zero
  intro i hi
  obtain ⟨a,c⟩ := mem_Ico.mp hi
  exact ite_eq_right (e.2 _ (by omega) (by omega))

theorem G_pos (hw : landmark w) (hn : w ≤ n) : 1 ≤ G w n := by
  have p : 0 < w := hw.elim (fun e => by omega) IsPrimePow.pos
  apply le_trans _ (count_mono (fun i => W i = w) hn)
  have t := count_succ (fun i => W i = w) (w-1)
  rw [Nat.sub_add_cancel p,W_fix hw,ite_eq_left rfl] at t
  rw [t]
  omega

theorem G_copy (e : Last b t) (w : ℕ) : G w b + G w t ≤ G w (b+1+t) := by
  unfold G
  rw [e.copy]
  omega

theorem half (hn : 2 ≤ n) : n ≤ 2 * F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨b,t,rfl,e⟩ := last_exists (show 0 < n by omega)
    have p : 2 ≤ b+1 := by
      by_contra! u
      exact e.2 2 u hn (.inr Nat.prime_two.isPrimePow)
    have h : F (b+1+t) = F b + 1 + F t := by
      unfold F
      rw [e.copy,ite_eq_left p]
    have v : t ≤ 2*F t + 1 := by
      by_cases a : 2 ≤ t
      · have := ih t (by omega) a
        omega
      omega
    by_cases a : 2 ≤ b
    · have := ih b (by omega) a
      omega
    have : b+1+t < 3 := by
      by_contra! u
      exact e.2 3 (by omega) u (.inr Nat.prime_three.isPrimePow)
    omega

theorem half_sharp : F 2 = 1 := by
  have u : W 1 = 1 := W_fix (.inl rfl)
  have v : W 2 = 2 := W_fix (.inr Nat.prime_two.isPrimePow)
  unfold F H
  rw [count_succ,count_succ,count_zero,u,v]
  simp

theorem complement (n : ℕ) : F n + G 1 n = n := by
  induction n with
  | zero => simp [F,G,H,count_zero]
  | succ n ih =>
    unfold F G H at *
    rw [count_succ,count_succ]
    rcases W_landmark (Nat.succ_pos n) with h|h
    · rw [h]
      simp only [Nat.not_ofNat_le_one,ite_false,ite_true] at *
      omega
    rw [ite_eq_left h.two_le,ite_eq_right h.ne_one]
    omega

end PrimeMap
