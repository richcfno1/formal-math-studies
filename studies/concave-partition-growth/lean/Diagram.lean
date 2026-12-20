import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ConeCount
open Finset

/-- Lemma 2.1, formula (5), with all part indices shifted down by one. -/
def Concave (p : ℕ → ℕ) : Prop :=
  Antitone p ∧ ∀ i j k : ℕ, i < j → j < k →
    p j * (k-i) < p i * (k-j) + p k * (j-i) + (k-i)

def Part (n : ℕ) := {p : ℕ → ℕ // Concave p ∧
  (∀ i : ℕ, n ≤ i → p i = 0) ∧ ∑ i ∈ range n, p i = n}

def count (n : ℕ) : ℕ := Nat.card (Part n)

theorem bounded {n : ℕ} (p : Part n) (i : ℕ) : p.1 i ≤ n := by
  by_cases h : n ≤ i
  · rw [p.2.2.1 _ h]
    exact Nat.zero_le _
  exact (single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))).trans
    p.2.2.2.le

instance (n : ℕ) : Finite (Part n) := by
  let f (p : Part n) (i : Fin n) : Fin (n+1) := ⟨p.1 i, Nat.lt_succ_of_le (bounded p _)⟩
  apply Finite.of_injective f
  intro p q e
  apply Subtype.ext
  funext i
  by_cases h : i < n
  · exact congrArg Fin.val (congrFun e ⟨i,h⟩)
  rw [p.2.2.1 i (by omega), q.2.2.1 i (by omega)]

abbrev Edge := ℕ × ℕ
abbrev Chain := List Edge

def Valid (e : Edge) : Prop := 0 < e.1 ∧ 0 < e.2
def slope (e : Edge) : ℚ := (e.2 : ℚ) / e.1
def Good (l : Chain) : Prop :=
  (∀ e ∈ l, Valid e) ∧ l.Pairwise fun e f => slope f < slope e

def width : Chain → ℕ
  | [] => 0
  | e::t => e.1 + width t

def height : Chain → ℕ
  | [] => 0
  | e::t => e.2 + height t

def rise (e : Edge) (x : ℕ) : ℕ :=
  (e.2 * (e.1 - x) + e.1 - 1) / e.1

def path : Chain → ℕ → ℕ
  | [], _ => 0
  | e::t, x => if x < e.1 then height t + rise e x else path t (x-e.1)

variable {e f : Edge} {l t : Chain} {x y : ℕ}

theorem empty : Good [] := by simp [Good]

theorem good_cons : Good (e::t) ↔ Valid e ∧ Good t ∧ ∀ f ∈ t, slope f < slope e := by
  simp only [Good,List.forall_mem_cons,List.pairwise_cons]
  tauto

theorem slope_lt (a : Valid e) (b : Valid f) :
    slope f < slope e ↔ f.2 * e.1 < e.2 * f.1 := by
  have u : (0:ℚ) < e.1 := by exact_mod_cast a.1
  have v : (0:ℚ) < f.1 := by exact_mod_cast b.1
  rw [slope,slope,div_lt_div_iff₀ v u]
  norm_cast

theorem ceiling {n a b : ℕ} (h : 0 < a) :
    (n+a-1)/a = b ↔ n ≤ b*a ∧ b*a < n+a := by
  constructor
  · rintro rfl
    have l := Nat.div_mul_le_self (n+a-1) a
    have u := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self ((n+a-1)/a))
    rw [Nat.succ_mul] at u
    omega
  rintro ⟨l,u⟩
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.add_mul,one_mul]
  omega

theorem rise_iff (a : Valid e) (h : x ≤ e.1) :
    rise e x = y ↔ e.2*e.1 ≤ y*e.1 + x*e.2 ∧ y*e.1 + x*e.2 < e.2*e.1 + e.1 := by
  rw [rise,ceiling a.1,Nat.mul_sub, mul_comm e.2 x]
  have g : x*e.2 ≤ e.2*e.1 := by rw [mul_comm e.2]; gcongr
  omega

theorem rise_bounds (a : Valid e) (h : x ≤ e.1) :
    e.2*e.1 ≤ rise e x*e.1 + x*e.2 ∧ rise e x*e.1 + x*e.2 < e.2*e.1 + e.1 :=
  (rise_iff a h).mp rfl

theorem path_zero (u : Good l) : path l 0 = height l := by
  cases l with
  | nil => rfl
  | cons e t =>
    have a := (good_cons.mp u).1
    have h : rise e 0 = e.2 := (rise_iff a (Nat.zero_le _)).mpr (by
      rw [zero_mul,add_zero]; exact ⟨le_rfl,Nat.lt_add_of_pos_right a.1⟩)
    rw [path,ite_eq_left a.1,h,height,add_comm]

theorem path_shift (e : Edge) (t : Chain) (x : ℕ) :
    path (e::t) (e.1+x) = path t x := by
  rw [path,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem path_stop (l : Chain) (h : width l ≤ x) : path l x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons e t ih =>
    rw [width] at h
    rw [path,ite_eq_right (by omega)]
    exact ih (by omega)
end ConeCount
