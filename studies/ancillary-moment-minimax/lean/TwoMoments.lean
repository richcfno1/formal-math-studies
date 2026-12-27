import Oracle
import Mathlib.Tactic.FinCases

/-! The first two moments of the ancillary sample size. Anchors at 1, 2 and 3. -/

noncomputable section
namespace Ancillary

open Finset

def nodes (i : Fin 3) : ℕ := i.val + 1

def lag (x : ℝ) : Fin 3 → ℝ :=
  ![(x-2)*(x-3)/2, -(x-1)*(x-3), (x-1)*(x-2)/2]

variable {J : Type} [Fintype J]

def rows (M : J → ℕ) (j : J) : Fin 3 → ℝ := lag (M j)

theorem three (p f : Fin 3 → ℝ) : mix p f = p 0*f 0 + p 1*f 1 + p 2*f 2 := by
  simp [mix,Fin.sum_univ_succ,add_assoc]

theorem node_pos (i : Fin 3) : 0 < nodes i := Nat.succ_pos _

theorem lag_sum (x : ℝ) : ∑ i, lag x i = 1 := by
  simp [Fin.sum_univ_succ,lag]
  ring

theorem lag_one (x : ℝ) : mix (lag x) (fun i => (nodes i : ℝ)) = x := by
  rw [three]
  norm_num [lag,nodes]
  ring

theorem lag_two (x : ℝ) : mix (lag x) (fun i => (nodes i : ℝ)^2) = x^2 := by
  rw [three]
  norm_num [lag,nodes]
  ring

theorem node_rigid {p q : Fin 3 → ℝ}
    (h : ∑ i, p i = ∑ i, q i)
    (u : mix p (fun i => nodes i) = mix q (fun i => nodes i))
    (v : mix p (fun i => (nodes i : ℝ)^2) = mix q (fun i => (nodes i : ℝ)^2)) :
    p = q := by
  norm_num [Fin.sum_univ_succ] at h
  norm_num [three,nodes] at u v
  funext i
  fin_cases i <;> norm_num <;> linarith

def Moments (p : Fin 3 → ℝ) (M : J → ℕ) (q : Fin 3 → ℝ) (u : J → ℝ) : Prop :=
  (∑ i, q i) + (∑ j, u j) = 1 ∧
  mix q (fun i => nodes i) + mix u (fun j => M j) = mix p (fun i => nodes i) ∧
  mix q (fun i => (nodes i : ℝ)^2) + mix u (fun j => (M j : ℝ)^2) =
    mix p (fun i => (nodes i : ℝ)^2)

theorem moments_iff {p : Fin 3 → ℝ} (hs : ∑ i, p i = 1)
    (M : J → ℕ) (q : Fin 3 → ℝ) (u : J → ℝ) :
    Moments p M q u ↔ q = residual p (rows M) u := by
  have t := total_mass u hs (A := rows M) (fun j => lag_sum _)
  have a := pay_moment p u (A := rows M) (X := fun i => nodes i) (Y := fun j => M j)
    (fun j => lag_one _)
  have b := pay_moment p u (A := rows M) (X := fun i => (nodes i : ℝ)^2)
    (Y := fun j => (M j : ℝ)^2) (fun j => lag_two _)
  constructor
  · rintro ⟨w,y,z⟩
    unfold pay at a b
    apply node_rigid <;> linarith
  · rintro rfl
    exact ⟨t,a,b⟩

theorem reciprocal_gap {n : ℕ} (hn : 4 ≤ n) {z : ℝ} (hz : 0 < z) :
    z/(n+z) ≤ mix (lag n) (fun i => z/(nodes i + z)) := by
  have a : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [three]
  norm_num [lag,nodes]
  have e : 0 ≤ ((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  field_simp
  linarith

theorem moments_disclosed {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {M : J → ℕ} (hm : ∀ j, 4 ≤ M j) {a R : ℝ} (ha : 0 < a) (b : Balance nodes p a R) :
    Disclosed nodes M p (rows M) R ∧
    ∀ L, Disclosed nodes M p (rows M) L → R ≤ L :=
  ⟨disclosed_upper node_pos (fun j => lt_of_lt_of_le (by decide) (hm j)) hp hs
    (fun j => lag_sum _) ha b (fun j _ hz => reciprocal_gap (hm j) hz),
    fun _ => disclosed_lower hp ha b⟩

theorem calibration_range {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) {a R : ℝ}
    (ha : 0 < a) (b : Balance nodes p a R) : 1 < a ∧ a < 2 := by
  have z : tiltGap nodes p a = 0 := by rw [gap_eq,b.1,b.2,sub_self]
  have f := hp 0
  have g := hp 1
  have h := hp 2
  have e : tiltGap nodes p 1 < 0 := by
    norm_num [tiltGap,three,edge,centre,nodes]
    linarith
  have y : 0 < tiltGap nodes p 2 := by
    norm_num [tiltGap,three,edge,centre,nodes]
    linarith
  constructor
  · by_contra! t
    rcases t.eq_or_lt with rfl|t
    · linarith
    · linarith [gap_mono node_pos hp ha.le t]
  · by_contra! t
    rcases t.eq_or_lt with w|t
    · rw [← w] at z; linarith
    · linarith [gap_mono node_pos hp (by norm_num) t]

end Ancillary
