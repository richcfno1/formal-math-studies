import Normalizer

noncomputable section
namespace ExtendedBell
open Finset


variable {K : Params} {a b i j : ℕ}

def rise (K : Params) := (K.map (fun a => a+2)).prod

theorem one_cons (a : ℕ) (K : Params) : Q (a ::ₘ K) 1 = (a+1)*Q K 1 := by
  rw [Q_cons,Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one]

theorem rise_cons (a : ℕ) (K : Params) : rise (a ::ₘ K) = (a+2)*rise K := by
  simp [rise]

theorem rise_eq (K : Params) : Q K 2 = rise K * Q K 1 := by
  induction K using Multiset.induction_on with
  | empty => simp [Q_empty,rise]
  | cons a K ih =>
    rw [Q_cons,rise_cons,one_cons,ih]
    norm_num [Nat.ascFactorial_succ]
    ring

theorem second_formula (K : Params) : B K 2 = 1 + (rise K:ℚ)/Q K 1 := by
  have := Q_pos K 1
  rw [second,ker,show 1+1= (2:ℕ) by rfl,rise_eq,Nat.cast_mul]
  field_simp

theorem second_obstruction (K : Params) (m : ℕ) :
    IntegerAt (m*B K 2) ↔ Q K 1 ∣ m*rise K := by
  rw [second_formula]
  have p := Q_pos K 1
  have z : (Q K 1:ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨s,h⟩
    have t : Q K 1 ∣ Q K 1*m + m*rise K := by
      refine ⟨s,?_⟩
      field_simp at h
      exact_mod_cast (show (Q K 1:ℚ)*m + (m:ℚ)*rise K = Q K 1*(s:ℚ) by linarith)
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr t
  rintro ⟨s,h⟩
  refine ⟨m+s,?_⟩
  have t : (m:ℚ)*rise K = (Q K 1:ℚ)*s := by exact_mod_cast h
  push_cast
  field_simp
  linarith

theorem necessary (h : Whole (B K)) : Q K 1 ∣ rise K := by
  simpa using (second_obstruction K 1).mp (by simpa using h 2)

theorem obstruction (a r m : ℕ) :
    IntegerAt (m * B (Multiset.replicate r a) 2) ↔ (a+1)^r ∣ m := by
  rw [second_obstruction]
  have t : Q (Multiset.replicate r a) 1 = (a+1)^r := by
    induction r with
    | zero => simp [Q_empty]
    | succ n ih => rw [Multiset.replicate_succ,one_cons,ih,pow_succ,mul_comm]
  have v : rise (Multiset.replicate r a) = (a+2)^r := by simp [rise]
  rw [t,v]
  have a' : Nat.Coprime ((a+1)^r) ((a+2)^r) :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).pow_left _).pow_right _
  exact ⟨a'.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem repeated_one (r : ℕ) : Factorial (Q (Multiset.replicate r 0)) := by
  induction r with
  | zero => intro a b; simp [Q_empty]
  | succ n ih =>
    have t := repeated (K := Multiset.range 1) (Factorial.box 1) ih
    simpa [Multiset.replicate_succ,Multiset.range_succ] using t

theorem repeated_iff (a r : ℕ) : Whole (B (Multiset.replicate r a)) ↔ a = 0 ∨ r = 0 := by
  constructor
  · intro h
    have w := (obstruction a r 1).mp (by simpa using h 2)
    have v := Nat.dvd_one.mp w
    by_cases u : r = 0
    · exact Or.inr u
    left
    have z := Nat.pow_le_pow_right (show 0 < a+1 by omega) (show 1 ≤ r by omega)
    rw [pow_one,v] at z
    omega
  rintro (rfl|rfl)
  · exact integral (repeated_one _)
  simpa using block 0

end ExtendedBell
