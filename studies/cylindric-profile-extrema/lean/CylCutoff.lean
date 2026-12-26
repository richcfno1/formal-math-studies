import CylEnds

/-!
# Coefficientwise limits and inversion

A finite cutoff of the periodic product computes every coefficient below
the next possible part. Conversely the first changed exponent is visible
with its exact multiplicity in the coefficient at that degree.
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section

variable {n d N L k h : ℕ} {P Q R S : Series}

def Agree (n : ℕ) (P Q : Series) : Prop := ∀ j ≤ n, coeff j P = coeff j Q

theorem agree_mul (hp : Agree n P Q) (hr : Agree n R S) : Agree n (P*R) (Q*S) := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun z hz => ?_
  have := mem_antidiagonal.mp hz
  rw [hp _ (by omega), hr _ (by omega)]

theorem agree_pow (hp : Agree n P Q) (m : ℕ) : Agree n (P^m) (Q^m) := by
  induction m with
  | zero => simp [Agree]
  | succ n ih => rw [pow_succ, pow_succ]; exact agree_mul ih hp

theorem agree_prod {s : Finset ℕ} {f g : ℕ → Series}
    (he : ∀ i ∈ s, Agree n (f i) (g i)) :
    Agree n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Agree]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact agree_mul (he _ (mem_insert_self _ _)) (ih fun i hi => he i (mem_insert_of_mem hi))

theorem agree_one (hd : n < d) : Agree n (part d) 1 := by
  intro j hj
  rw [part, coeff_mk, coeff_one]
  by_cases h : j = 0
  · simp [h]
  rw [ite_eq_right h, ite_eq_right (fun hv => (show j < d by omega).not_ge
    (Nat.le_of_dvd (by omega) hv))]

theorem row_fixed (hd : 0 < d) (hn : n ≤ (L+1)*N) : Agree n (row N (L+1) d) (row N L d) := by
  have he : row N (L+1) d = row N L d * part (d+(L+1)*N) := by
    rw [row, row, tail, tail, prod_range_succ, mul_assoc]
  rw [he]
  have h := agree_mul (P := row N L d) (Q := row N L d) (fun _ _ => rfl)
    (agree_one (show n < d+(L+1)*N by omega))
  rwa [mul_one] at h

theorem euler_fixed {w : ℕ → ℕ} (hw : w 0 = 0) (hn : n ≤ (L+1)*N) :
    Agree n (euler N (L+1) w) (euler N L w) := by
  refine agree_prod fun d _ => ?_
  by_cases hd : d = 0
  · simp [hd,hw,Agree]
  exact agree_pow (row_fixed (by omega) hn) _

def count (A : Profile k h) (n : ℕ) : ℤ :=
  coeff n (euler (k+h) n (spectrum A))

theorem stable (A : Profile k h) (hk : 0 < k) (hn : n ≤ (L+1)*(k+h)) :
    count A n = coeff n (euler (k+h) L (spectrum A)) := by
  have hstable (a b : ℕ) (ha : n ≤ (a+1)*(k+h)) (hab : a ≤ b) :
      coeff n (euler (k+h) b (spectrum A)) = coeff n (euler (k+h) a (spectrum A)) := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hb := ha.trans (Nat.mul_le_mul_right (k+h) (Nat.succ_le_succ hab))
      exact (euler_fixed (spectrum_zero A hk) hb n le_rfl).trans ih
  rcases le_total L n with hle | hle
  · exact hstable L n hn hle
  · have hb : n ≤ (n+1)*(k+h) :=
      (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (hstable n L hb hle).symm

theorem constant_part (d : ℕ) : constantCoeff (part d) = 1 := by
  simp [part]

theorem coeff_add_part (hp : constantCoeff P = 1) (hd : 0 < d) :
    coeff d (P * part d) = coeff d P + 1 := by
  have he : P * part d - X^d * (P * part d) = P := by
    rw [show P * part d - X^d * (P * part d) = P * ((1-X^d) * part d) by ring,
      part_inverse hd, mul_one]
  have ha := congrArg (coeff d) he
  rw [map_sub, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul constantCoeff, hp, constant_part, one_mul] at ha
  exact (sub_eq_iff_eq_add.mp ha)

theorem coeff_many (hp : constantCoeff P = 1) (hd : 0 < d) (a : ℕ) :
    coeff d (P * part d ^ a) = coeff d P + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, coeff_add_part (by simp [hp,constant_part]) hd, ih,
      Nat.cast_add, Nat.cast_one, add_assoc]

def prefixProd (w : ℕ → ℕ) (d : ℕ) : Series :=
  ∏ j ∈ range d, part j ^ w j

theorem finite_reduce (w : ℕ → ℕ) (hn : n ≤ N) :
    coeff n (euler N 0 w) = coeff n (prefixProd w (n+1)) := by
  have he : euler N 0 w = prefixProd w (N+1) := by
    simp [euler,row,tail,prefixProd]
  rw [he]
  clear he
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    refine Eq.trans ?_ ih
    unfold prefixProd
    rw [prod_range_succ _ (m+1)]
    have hp := agree_pow (agree_one (show n < m+1 by omega)) (w (m+1))
    rw [one_pow] at hp
    have h' := agree_mul (P := prefixProd w (m+1)) (Q := prefixProd w (m+1))
      (fun _ _ => rfl) hp
    rw [mul_one] at h'
    exact h' n le_rfl

theorem triangular (A : Profile k h) (hk : 0 < k) (hd : 0 < d) (hle : d ≤ k+h) :
    count A d = coeff d (prefixProd (spectrum A) d) + spectrum A d := by
  rw [stable A hk (L := 0) (by simpa using hle), finite_reduce _ hle,
    prefixProd, prod_range_succ, coeff_many (by simp [constant_part]) hd]
  rfl

theorem first_change (A B : Profile k h) (hk : 0 < k) (hd : 0 < d) (hle : d ≤ k+h)
    (he : ∀ j < d, spectrum A j = spectrum B j) :
    count A d - count B d = (spectrum A d : ℤ) - spectrum B d := by
  have hp : prefixProd (spectrum A) d = prefixProd (spectrum B) d := by
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_range.mp hj)]
  rw [triangular A hk hd hle, triangular B hk hd hle, hp]
  omega

end
end Cylinder
