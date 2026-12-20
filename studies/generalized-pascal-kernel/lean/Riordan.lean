import Pascal
open PowerSeries
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R] (a b : R)

def G := invOfUnit (1 - C a*X) 1
def F := X*(1+C b*X)*G a^2
def entry (n k : ℕ) := coeff n (G a * F a b ^ k)
def column (k : ℕ) : PowerSeries R := mk fun n => (row a b n).coeff k

theorem Ginv : (1-C a*X)*G a = 1 := mul_invOfUnit _ _ (by simp)

theorem colZero : column a b 0 = G a := by
  have hz : (1-C a*X)*column a b 0 = 1 := by
    rw [sub_mul,one_mul,mul_assoc]
    ext n
    cases n with
    | zero => simp [column,first]
    | succ n => simp [coeff_succ_X_mul,column,first,pow_succ',coeff_one]
  rw [←one_mul (column a b 0), ← Ginv a,mul_comm _ (G a),mul_assoc,hz,mul_one]

theorem colStep (k : ℕ) : (1-C a*X)^2 * column a b (k+1) =
    X*(1+C b*X) * column a b k := by
  have e (p : PowerSeries R) :
      (1-C a*X)^2 * p = p - C (2*a)*(X*p) + C (a^2)*(X*(X*p)) := by
    simp only [map_mul,map_ofNat,map_pow]
    ring
  have d (p : PowerSeries R) : X*(1+C b*X)*p = X*p + C b*(X*(X*p)) := by ring
  rw [e,d]
  ext n
  match n with
  | 0 => simp only [map_add,map_sub,coeff_C_mul,coeff_zero_X_mul,column,coeff_mk,row,P]
         simp [Polynomial.coeff_one]
  | 1 =>
    simp only [map_add,map_sub,coeff_C_mul,show 1=Nat.succ 0 from rfl,
      coeff_succ_X_mul,coeff_zero_X_mul,column,coeff_mk]
    simp [row,P,parameter,Polynomial.coeff_X,Polynomial.coeff_one]
  | n+2 =>
    simp only [map_add,map_sub,coeff_C_mul,coeff_succ_X_mul,column,coeff_mk]
    exact recurrence a b n k

theorem riordan (k : ℕ) : column a b k = G a * F a b ^ k := by
  induction k with
  | zero => simp [colZero]
  | succ k ih =>
    calc
      _ = G a^2 * ((1-C a*X)^2 * column a b (k+1)) := by
        rw [←mul_assoc,mul_comm (G a^2),←mul_pow,Ginv,one_pow,one_mul]
      _ = _ := by rw [colStep,ih,pow_succ,F]; ring

theorem coefficient (n k : ℕ) : entry a b n k = (row a b n).coeff k := by
  rw [entry,←riordan,column,coeff_mk]

open Polynomial in
def journalRow (n : ℕ) : R[X] := ∑ k ∈ Finset.range (n+1), Polynomial.C (entry a b n k) * Polynomial.X ^ k

theorem journalRow_eq : journalRow a b = row a b := by
  funext n
  have h : (row a b n).natDegree < n+1 := Nat.lt_succ_of_le (degreeP _ _ _ _)
  simp only [journalRow,coefficient,← Polynomial.as_sum_range_C_mul_X_pow' _ h]

end Barry
