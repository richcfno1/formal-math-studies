import Mark

namespace Harmonic

open SimpleGraph
open scoped Classical

def rate (d m : ℕ) : ℚ := 24 / ((d:ℚ)+m)

def mid (d : ℕ) := rate d 2
def top (d : ℕ) := rate d 1
def bump (d : ℕ) : ℚ := if d ≤ 3 then 1 else 0

theorem ordered (d : ℕ) : mid d ≤ top d := by
  unfold mid top rate
  apply div_le_div_of_nonneg_left <;> norm_num
  positivity

theorem bump_le {d : ℕ} (h : 2 ≤ d) : mid d+bump d ≤ top d := by
  unfold bump
  split
  · interval_cases d <;> norm_num [mid,top,rate]
  simpa using ordered d

theorem drop {p d u : ℕ} (hp : 2 ≤ p) (hd : u ≤ d) :
    rate p u - rate p d ≤ rate 2 u - rate 2 d := by
  have v : (2:ℚ) ≤ p := by exact_mod_cast hp
  have w : (u:ℚ) ≤ d := by exact_mod_cast hd
  have pos : (0:ℚ) < p := by linarith
  have form (a : ℕ) (q : (0:ℚ) < a) :
      rate a u-rate a d=24*((d:ℚ)-u)/(((a:ℚ)+u)*(a+d)) := by
    unfold rate
    field_simp
    ring
  rw [form p pos,form 2 (by norm_num)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by push_cast; linarith) (by push_cast; linarith) (by positivity) (by positivity))

theorem parent0 {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    top p-rate p d ≤ 8-mid d := by
  have h := drop (u:=1) hp hd
  norm_num [top,mid,rate,add_comm] at h ⊢
  exact h

theorem parent1 {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    mid p-rate p d ≤ 6-mid d := by
  have h := drop (u:=2) hp hd
  norm_num [mid,rate,add_comm] at h ⊢
  exact h

theorem floor {d m : ℕ} (h : m ≤ d) : (m:ℚ)*mid m ≤ (d:ℚ)*mid d := by
  have b : (m:ℚ) ≤ d := by exact_mod_cast h
  unfold mid rate
  push_cast
  field_simp
  linarith

theorem highTop (d : ℕ) : (d:ℚ)*top d-14=10-24/((d:ℚ)+1) := by
  unfold top rate
  push_cast
  field_simp
  ring

theorem lowA {d : ℕ} (h : 2 ≤ d) :
    4 ≤ (d:ℚ)*mid d-8 ∧ (3 ≤ d → 6 ≤ (d:ℚ)*mid d-8) := by
  constructor
  · have z := floor h
    norm_num [mid,rate] at z ⊢
    linarith
  intro a
  have z := floor a
  norm_num [mid,rate] at z ⊢
  linarith

theorem lowB {d : ℕ} (h : 2 ≤ d) :
    0 ≤ ((d:ℚ)-1)*top d+mid d-14 ∧
    (3 ≤ d → 2 ≤ ((d:ℚ)-1)*top d+mid d-14) := by
  by_cases a : 4 ≤ d
  · have z := floor a
    have u : (16:ℚ) ≤ d*mid d := by norm_num [mid,rate] at z ⊢; exact z
    have v : (0:ℚ) ≤ d-1 := by
      have : (4:ℚ) ≤ d := by exact_mod_cast a
      linarith
    have f := mul_le_mul_of_nonneg_left (ordered d) v
    constructor <;> intros <;> linarith
  interval_cases d <;> norm_num [mid,top,rate]

theorem lowC {d : ℕ} (h : 2 ≤ d) :
    0 ≤ (d:ℚ)*mid d+bump d-13 ∧ (3 ≤ d → 2 ≤ (d:ℚ)*mid d+bump d-13) := by
  by_cases a : 4 ≤ d
  · have z := floor a
    have u : (16:ℚ) ≤ d*mid d := by norm_num [mid,rate] at z ⊢; exact z
    have b : 0 ≤ bump d := by unfold bump; split <;> norm_num
    constructor <;> intros <;> linarith
  interval_cases d <;> norm_num [mid,bump,rate]

theorem rootC {d : ℕ} (h : 2 ≤ d) :
    6 ≤ (d:ℚ)*mid d+bump d-7 ∧ (3 ≤ d → 8 ≤ (d:ℚ)*mid d+bump d-7) ∧
    (5 ≤ d → 10 ≤ (d:ℚ)*mid d+bump d-7) := by
  by_cases a : 5 ≤ d
  · have z := floor a
    have u : (17:ℚ) ≤ d*mid d := by norm_num [mid,rate] at z ⊢; linarith
    have b : 0 ≤ bump d := by unfold bump; split <;> norm_num
    constructor
    · linarith
    constructor <;> intros <;> linarith
  interval_cases d <;> norm_num [mid,bump,rate]

end Harmonic
