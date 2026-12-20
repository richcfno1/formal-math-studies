import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

open scoped Classical

def Legal (S : Finset ℕ) (m : ℕ) (L : Finset ℕ) : Prop :=
  (∀ i ∈ L, 1 ≤ i ∧ i ≤ m) ∧ ∀ i ∈ L, ∀ j ∈ L, i<j → j-i ∉ S

def Rep (S : Finset ℕ) (a : ℕ → ℕ) (m x : ℕ) : Prop :=
  ∃ L, Legal S m L ∧ ∑ i ∈ L, a i = x

def Source (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → IsLeast {x : ℕ | 0<x ∧ ¬Rep S a (n-1) x} (a n)

theorem ordered (h : 0 ∉ S) :
    Legal S m L ↔ (∀ i ∈ L, 1 ≤ i ∧ i ≤ m) ∧
      ∀ i ∈ L, ∀ j ∈ L, (i-j)+(j-i) ∉ S := by
  refine ⟨fun ⟨b,g⟩ => ⟨b,?_⟩,fun ⟨b,g⟩ => ⟨b,?_⟩⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with e|rfl|e
    · simpa [Nat.sub_eq_zero_of_le e.le] using g i hi j hj e
    · simpa using h
    simpa [Nat.sub_eq_zero_of_le e.le] using g j hj i hi e
  intro i hi j hj ij
  simpa [Nat.sub_eq_zero_of_le ij.le] using g i hi j hj

theorem restrict (p : Legal S m L) {T : Finset ℕ} (h : T ⊆ L) (b : ∀ j ∈ T, j ≤ n) :
    Legal S n T :=
  ⟨fun _ hi => ⟨(p.1 _ (h hi)).1,b _ hi⟩, fun _ hi _ hj => p.2 _ (h hi) _ (h hj)⟩

theorem sub (p : Legal S m L) : L ⊆ Icc 1 m := fun _ e => mem_Icc.mpr (p.1 _ e)

theorem congr_rep {b : ℕ → ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → a i = b i) :
    Rep S a m x ↔ Rep S b m x := by
  unfold Rep
  refine exists_congr fun t => and_congr_right fun p => ?_
  rw [sum_congr (s₁:=t) (s₂:=t) rfl (fun i hi => h i (p.1 _ hi).1 (p.1 _ hi).2)]

theorem gap_exists (S : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) :
    ∃ x : ℕ, 0<x ∧ ¬Rep S a m x := by
  refine ⟨(∑ i ∈ Icc 1 m, a i)+1,Nat.succ_pos _,?_⟩
  rintro ⟨L,h,e⟩
  have t := sum_le_sum_of_subset (f:=a) (sub h)
  omega


def build (S : Finset ℕ) : ℕ → ℕ :=
  Nat.strongRec fun n f => Nat.find (gap_exists S (fun i => if h : i<n then f i h else 0) (n-1))

theorem construction (S : Finset ℕ) : Source S (build S) := by
  intro n hn
  let b : ℕ → ℕ := fun i => dite (i<n) (fun _ => build S i) (fun _ => 0)
  have e : build S n = Nat.find (gap_exists S b (n-1)) := by
    unfold build
    rw [Nat.strongRec_eq]
    exact rfl
  have t (x : ℕ) : Rep S b (n-1) x ↔ Rep S (build S) (n-1) x :=
    congr_rep (fun i _ hi => by simp [b,show i<n by omega])
  rw [e]
  exact ⟨⟨(Nat.find_spec (gap_exists S b (n-1))).1,fun r => (Nat.find_spec (gap_exists S b (n-1))).2 ((t _).mpr r)⟩,
    fun x hx => Nat.find_min' _ ⟨hx.1,fun r => hx.2 ((t _).mp r)⟩⟩

theorem unique {b : ℕ → ℕ} (p : Source S a) (q : Source S b) (hn : 1 ≤ n) :
    a n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e : {x : ℕ | 0<x ∧ ¬Rep S a (n-1) x} = {x : ℕ | 0<x ∧ ¬Rep S b (n-1) x} := by
      ext x
      exact and_congr_right fun _ => not_congr (congr_rep (fun i hi h => ih i (by omega) hi))
    have t := p n hn
    rw [e] at t
    exact t.unique (q n hn)

end
end Lid
