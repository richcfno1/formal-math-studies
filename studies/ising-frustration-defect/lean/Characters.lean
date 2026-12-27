import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]

structure Spin (G : Type*) [AddGroup G] where
  val : G → ℝ
  add : ∀ x y, val (x + y) = val x * val y
  self : ∀ x, val x * val x = 1

instance : CoeFun (Spin G) (fun _ => G → ℝ) := ⟨Spin.val⟩

def unitSpin : Spin G := ⟨fun _ => 1, by simp, by simp⟩

def bundle (c : E → Spin G) (B : Finset E) : Spin G where
  val x := ∏ i ∈ B, c i x
  add x y := by simp only [Spin.add, prod_mul_distrib]
  self x := by rw [← prod_mul_distrib]; simp [Spin.self]

theorem sign_abs {v : ℝ} (hv : v * v = 1) : |v| = 1 := by
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos h]
    nlinarith

theorem spin_abs (a : Spin G) (x : G) : |a x| = 1 := sign_abs (a.self x)

def Represents (c : E → Spin G) (a : Spin G) (B : Finset E) : Prop :=
  ∀ x, bundle c B x = a x

def Irred (c : E → Spin G) (a : Spin G) (B : Finset E) : Prop :=
  Represents c a B ∧ ∀ D ⊆ B, Represents c a D → D = B

def reps (c : E → Spin G) (a : Spin G) (S : Finset E) :=
  S.powerset.filter (Represents c a)

def atoms (c : E → Spin G) (a : Spin G) (S : Finset E) :=
  S.powerset.filter (Irred c a)

variable {c : E → Spin G} {a : Spin G} {S B D : Finset E}

theorem mem_reps : B ∈ reps c a S ↔ B ⊆ S ∧ Represents c a B := by
  simp [reps]

theorem mem_atoms : B ∈ atoms c a S ↔ B ⊆ S ∧ Irred c a B := by
  simp [atoms]

theorem atom_below (h : B ∈ reps c a S) :
    ∃ D ∈ atoms c a S, D ⊆ B := by
  obtain ⟨hB, hr⟩ := mem_reps.mp h
  obtain ⟨D, hD, hm⟩ := exists_min_image (reps c a B) card
    ⟨B, mem_reps.mpr ⟨Subset.rfl, hr⟩⟩
  obtain ⟨hDB, hrD⟩ := mem_reps.mp hD
  exact ⟨D, mem_atoms.mpr ⟨hDB.trans hB, hrD, fun F hF hf =>
    eq_of_subset_of_card_le hF (hm _ (mem_reps.mpr ⟨hF.trans hDB, hf⟩))⟩, hDB⟩

theorem neutral_diff [DecidableEq E] (h : D ⊆ B)
    (hb : Represents c a B) (hd : Represents c a D) :
    Represents c unitSpin (B \ D) := by
  intro x
  have hprod : bundle c (B \ D) x * bundle c D x = bundle c B x := prod_sdiff h
  rw [hb x, hd x] at hprod
  change _ = (1 : ℝ)
  calc
    _ = bundle c (B \ D) x * a x * a x := by rw [mul_assoc, a.self, mul_one]
    _ = 1 := by rw [hprod, a.self]

theorem no_loop [DecidableEq E] (h : Irred c a B) (hD : D ⊆ B)
    (hd : Represents c unitSpin D) : D = ∅ := by
  have hh : Represents c a (B \ D) := by
    intro x
    have he : bundle c (B \ D) x * bundle c D x = bundle c B x := prod_sdiff hD
    rw [hd x, h.1 x] at he
    exact (mul_one _).symm.trans he
  have he := h.2 _ sdiff_subset hh
  exact (Finset.sdiff_sdiff_eq_self hD).symm.trans (by rw [he, Finset.sdiff_self])

section Mean
variable [Fintype G]

def avg (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

theorem avg_const (t : ℝ) : avg (fun _ : G => t) = t := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

section
omit [AddGroup G]

theorem avg_mul (f : G → ℝ) (t : ℝ) :
    avg (fun x => f x * t) = avg f * t := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div]

theorem mul_avg (t : ℝ) (f : G → ℝ) :
    avg (fun x => t * f x) = t * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sub (f g : G → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_sum (U : Finset E) (f : E → G → ℝ) :
    avg (fun x => ∑ i ∈ U, f i x) = ∑ i ∈ U, avg (f i) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_comm (f : G → G → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

end

theorem avg_shift (x : G) (f : G → ℝ) : avg (fun y => f (x + y)) = avg f :=
  congrArg (fun r : ℝ => r / Fintype.card G) (Equiv.sum_comp (Equiv.addLeft x) f)

omit [AddGroup G] in
theorem avg_mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_nonneg {f : G → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  (avg_const (G := G) 0).symm.le.trans (avg_mono h)

theorem orthogonal (b : Spin G) (h : ¬ ∀ x, b x = a x) :
    avg (fun x => a x * b x) = 0 := by
  obtain ⟨y, hy⟩ := not_forall.mp h
  have hz := avg_shift y (fun x => a x * b x)
  have he : (fun x => a (y + x) * b (y + x)) =
      (fun x => (a y * b y) * (a x * b x)) := by
    funext x
    rw [a.add, b.add]
    ring
  rw [he, mul_avg] at hz
  by_contra hn
  have hv : a y * b y = 1 := mul_right_cancel₀ hn (hz.trans (one_mul _).symm)
  apply hy
  calc
    _ = a y * (a y * b y) := by rw [← mul_assoc, a.self, one_mul]
    _ = a y := by rw [hv, mul_one]
end Mean

end Frustration
