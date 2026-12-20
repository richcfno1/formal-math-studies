import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace SQ
abbrev Digit := Fin 3
abbrev Word := ℕ → Bool

noncomputable def value : List Digit → ℝ
  | [] => 0
  | d::ds => d.val + (3/2:ℝ)*value ds

def weight : List Digit → ℕ
  | [] => 0
  | d::ds => 2^(ds.length+1)*d.val + 3*weight ds

def total (ds : List Digit) := (ds.map Fin.val).sum

theorem scaled (ds : List Digit) : (weight ds:ℝ) = 2^ds.length*value ds := by
  induction ds with
  | nil => simp [weight,value]
  | cons d ds ih =>
    simp only [weight,value,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,ih,pow_succ]
    ring

theorem represents (ds : List Digit) (n : ℕ) :
    value ds = n ↔ weight ds = 2^ds.length*n := by
  have h : (0:ℝ) < 2^ds.length := by positivity
  rw [← mul_right_inj' h.ne',← scaled]
  norm_cast

theorem tail_iff (d : Digit) (ds : List Digit) (n : ℕ) :
    value (d::ds) = n ↔ d.val = n%3 ∧ value ds = ((2*(n/3) : ℕ) : ℝ) := by
  rw [represents,represents,weight,List.length_cons]
  have hp : 0 < (2:ℕ)^(ds.length+1) := Nat.pow_pos (by decide)
  constructor
  · intro h
    have hd : d.val ≤ n := Nat.le_of_mul_le_mul_left (by omega) hp
    have he : 3 ∣ 2^(ds.length+1)*(n-d.val) := by
      refine ⟨weight ds,?_⟩
      rw [Nat.mul_sub]
      omega
    have hf := ((show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_left he
    have de : d.val = n%3 := by omega
    refine ⟨de,?_⟩
    have hn : n = d.val + 3*(n/3) := by omega
    have q := congrArg (2^(ds.length+1) * ·) hn
    rw [pow_succ] at h q
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    rw [← h] at q
    nlinarith only [q]
  · rintro ⟨e,g⟩
    rw [e,g,pow_succ]
    have u := congrArg (2^ds.length * 2 * ·) (Nat.mod_add_div n 3)
    nlinarith only [u]

def reprAux : ℕ → ℕ → List Digit
  | 0, _ => []
  | k+1, n => if n=0 then [] else ⟨n%3,by omega⟩ :: reprAux k (2*(n/3))

def digits (n : ℕ) := reprAux n n

theorem repr_correct (k n : ℕ) (h : n ≤ k) : value (reprAux k n) = n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by omega
    simp [this,reprAux,value]
  | succ k ih =>
    rw [reprAux]
    split
    · subst n; simp [value]
    · apply (tail_iff ..).mpr
      exact ⟨rfl, ih _ (by omega)⟩

theorem digits_correct (n : ℕ) : value (digits n) = n := repr_correct n n le_rfl

theorem total_unique (ds xs : List Digit) (n : ℕ)
    (hd : value ds = n) (hx : value xs = n) : total ds = total xs := by
  have zero_sum (ys : List Digit) (h : value ys = 0) : total ys = 0 := by
    induction ys with
    | nil => rfl
    | cons d ys ih =>
      have e := (tail_iff d ys 0).mp (by simpa using h)
      simp only [total,List.map_cons,List.sum_cons]
      rw [e.1]
      simpa [total] using ih (by simpa using e.2)
  induction ds generalizing xs n with
  | nil =>
    have : n=0 := Nat.cast_eq_zero.mp (by simpa [value] using hd.symm : (n:ℝ)=0)
    subst n
    exact (zero_sum _ (by simpa using hx)).symm
  | cons d ds ih =>
    cases xs with
    | nil =>
      have : n=0 := Nat.cast_eq_zero.mp (by simpa [value] using hx.symm : (n:ℝ)=0)
      subst n
      exact zero_sum _ (by simpa using hd)
    | cons x xs =>
      obtain ⟨a,b⟩ := (tail_iff ..).mp hd
      obtain ⟨c,e⟩ := (tail_iff ..).mp hx
      have t := ih xs _ b e
      simp only [total,List.map_cons,List.sum_cons] at t ⊢
      rw [a,c,t]

def X (n : ℕ) : Bool := decide (total (digits n) % 2 = 1)
def t (n : ℕ) : Bool := X (2*n)

theorem original (n : ℕ) (ds : List Digit) (h : value ds = n) :
    X n = decide (total ds % 2 = 1) := by
  rw [X,total_unique (digits n) ds n (digits_correct n) h]

theorem digit_rule (n : ℕ) :
    total (digits n) = n%3 + total (digits (2*(n/3))) := by
  let d : Digit := ⟨n%3,by omega⟩
  have e := (tail_iff d (digits (2*(n/3))) n).mpr ⟨rfl,digits_correct _⟩
  rw [total_unique _ _ _ (digits_correct n) e]
  simp [total,d]

theorem x_rule (n : ℕ) :
    X n = if n%3=1 then !(t (n/3)) else t (n/3) := by
  unfold t X
  rw [digit_rule n]
  split <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not] <;> omega

theorem t_rule (n : ℕ) :
    t n = if n%3=2 then !(t (2*n/3)) else t (2*n/3) := by
  rw [t,x_rule]
  split <;> split <;> first | rfl | omega

end SQ
