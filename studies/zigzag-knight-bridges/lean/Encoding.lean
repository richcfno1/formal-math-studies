import Stein

open Finset
namespace Zigzag
noncomputable section

abbrev Move := ℕ × ℤ

def knight (u : Move) : Prop :=
  u = (1,2) ∨ u = (1,-2) ∨ u = (2,1) ∨ u = (2,-1)

def direction (e : Bool) (k : ℕ) : Bool := if k%2 = 0 then e else !e

def step (e : Bool) (A : Finset ℕ) (j : ℕ) : Move :=
  (1 + if j ∈ A then 1 else 0,
   (if e then (1:ℤ) else -1) * (2 - if j ∈ A then 1 else 0))

def decode (p : Mask) (k : ℕ) : Move :=
  if k%2 = 0 then step p.1 p.2.1 (k/2) else step (!p.1) p.2.2 (k/2)

def Walk (n i : ℕ) (d : ℕ → Move) : Prop :=
  (∀ k < i, knight (d k)) ∧
  (∀ k, k+1 < i → ((0 < (d k).2) ↔ ¬0 < (d (k+1)).2)) ∧
  ∑ k ∈ range i, (d k).1 = n ∧ ∑ k ∈ range i, (d k).2 = 0

theorem pair_split {G : Type} [AddCommMonoid G] (f : ℕ → G) (i : ℕ) :
    ∑ k ∈ range i, f k = (∑ j ∈ range (a i), f (2*j)) +
      ∑ j ∈ range (b i), f (2*j+1) := by
  induction i with
  | zero => simp [a,b]
  | succ i ih =>
    rw [sum_range_succ,ih]
    by_cases h : i%2 = 0
    · have e : 2*a i = i := by unfold a;omega
      rw [show a (i+1) = a i+1 by unfold a;omega,
          show b (i+1) = b i by unfold b;omega,sum_range_succ,e]
      ac_rfl
    · have e : 2*b i+1 = i := by unfold b;omega
      rw [show a (i+1) = a i by unfold a;omega,
          show b (i+1) = b i+1 by unfold b;omega,sum_range_succ,e,add_assoc]

theorem step_sums {A : Finset ℕ} {k : ℕ} (h : A ⊆ range k) (e : Bool) :
    (∑ j ∈ range k, (step e A j).1) = k+A.card ∧
    (∑ j ∈ range k, (step e A j).2) =
      (if e then (1:ℤ) else -1) * (2*k-A.card) := by
  simp only [step,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    card_range,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp [mul_comm]

theorem decode_even (p : Mask) (j : ℕ) : decode p (2*j) = step p.1 p.2.1 j := by
  simp [decode]

theorem decode_odd (p : Mask) (j : ℕ) : decode p (2*j+1) = step (!p.1) p.2.2 j := by
  simp [decode,show (2*j+1)/2 = j by omega]

theorem endpoint {p : Mask} {i : ℕ}
    (hx : p.2.1 ⊆ range (a i)) (hy : p.2.2 ⊆ range (b i)) :
    (∑ k ∈ range i, (decode p k).1) = width i p ∧
    (∑ k ∈ range i, (decode p k).2) = altitude i p := by
  rw [pair_split _ i,pair_split (fun k => (decode p k).2) i]
  simp_rw [decode_even,decode_odd]
  rw [(step_sums hx p.1).1,(step_sums hx p.1).2,(step_sums hy (!p.1)).1,
    (step_sums hy (!p.1)).2]
  have ha : a i + b i = i := by unfold a b; omega
  constructor
  · unfold width
    omega
  · cases he : p.1 <;> simp [altitude,he] <;> omega

theorem moves (p : Mask) (k : ℕ) :
    knight (decode p k) ∧ (0 < (decode p k).2 ↔ direction p.1 k) := by
  rcases show k%2 = 0 ∨ k%2 = 1 by omega with hk|hk <;>
    cases he : p.1 <;> simp [knight,decode,direction,he,step,hk] <;>
    split_ifs <;> grind

theorem directions (e : Bool) (k : ℕ) :
    direction e k = !direction e (k+1) := by
  unfold direction
  split_ifs <;> simp_all <;> omega

theorem walk_of_mem {n i : ℕ} {p : Mask} (h : p ∈ paths n i) :
    Walk n i (decode p) := by
  have hp := paths_iff.mp h
  obtain ⟨hw,he⟩ := endpoint hp.2.1 hp.2.2.1
  obtain ⟨_,h1,h2⟩ := mem_filter.mp h
  refine ⟨fun k _ => (moves p k).1,fun k _ => ?_,hw.trans h1,he.trans h2⟩
  rw [(moves p k).2,(moves p (k+1)).2,directions p.1 k]
  simp

end
end Zigzag
