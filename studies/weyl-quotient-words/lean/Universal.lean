import Shift

/-!
# Lifting a finite scan into every algebra with the defining relations

The columns u^i d^(p-1) separate all elements by downward induction.
This bypasses a normal form or dimension assumption on the algebra.
-/
namespace WeylWalk

variable {p N : ℕ} {R : Type} [Ring R] {u d : R}

theorem commute_right (h : d*u = u*d + 1) (n : ℕ) :
    d*u^(n+1) = u^(n+1)*d + (n+1) • u^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ _ (n+1), ← mul_assoc, ih, add_mul, mul_assoc, h, mul_add,
      mul_one, smul_mul_assoc, ← pow_succ, succ_nsmul _ (n+1)]
    rw [mul_assoc, add_assoc, add_comm (u^(n+1))]

theorem commute_left (h : d*u = u*d + 1) (n : ℕ) :
    d^(n+1)*u = u*d^(n+1) + (n+1) • d^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ' _ (n+1), mul_assoc, ih, mul_add, ←mul_assoc, h, add_mul,
      one_mul, mul_smul_comm, ← pow_succ', succ_nsmul _ (n+1)]
    rw [← mul_assoc, add_assoc, add_comm (d^(n+1))]

theorem step_column (h : d*u = u*d + 1) (hp : 0 < p) (hd : d^p = 0)
    (hu : N ≠ 0 → u^N = 0) (s : Step) (i : ℕ) :
    operator u d s * (u^i * d^(p-1)) = weight N s i • (u^(next s i) * d^(p-1)) := by
  cases s with
  | U =>
    rw [operator,←mul_assoc,←pow_succ',next,weight]
    split
    · rename_i hw
      have hn : N ≠ 0 := by intro he; simp [he] at hw
      have hl := Nat.le_of_dvd (Nat.succ_pos _) hw
      rw [pow_eq_zero_of_le hl (hu hn),zero_mul,zero_smul]
    · exact (one_smul ℕ _).symm
  | D =>
    have hj : d*d^(p-1) = 0 := by rw [←pow_succ',Nat.sub_add_cancel hp,hd]
    cases i with
    | zero => simp [operator,weight,hj]
    | succ n =>
      rw [operator,←mul_assoc,commute_right h,add_mul,mul_assoc,hj,mul_zero,zero_add,
        smul_mul_assoc]
      rfl

theorem word_column (h : d*u = u*d + 1) (hp : 0 < p) (hd : d^p = 0)
    (hu : N ≠ 0 → u^N = 0) (w : Word) (i : ℕ) :
    act u d w * (u^i * d^(p-1)) = gain N w i • (u^(target w i) * d^(p-1)) := by
  induction w generalizing i with
  | nil => simp [act,target,gain]
  | cons s w ih =>
    rw [act,mul_assoc,step_column h hp hd hu,mul_smul_comm,ih,gain,target,mul_smul]

variable (K : Type) [Field K] [CharP K p] [Algebra K R]

include K in
theorem separate_columns (h : d*u = u*d + 1) (z : R) (k : ℕ) (hk : k < p)
    (he : ∀ i ≤ k, z*(u^i*d^k) = 0) : z = 0 := by
  induction k with
  | zero => simpa using he 0 le_rfl
  | succ k ih =>
    apply ih (by omega)
    intro i hi
    have h₁ := congrArg (· * u) (he i (by omega))
    rw [mul_assoc,mul_assoc,commute_left h,mul_add,←mul_assoc,←pow_succ,
      mul_smul_comm,mul_add,he _ (by omega),zero_add,mul_smul_comm,zero_mul] at h₁
    have hn : ((k+1 : ℕ) : K) ≠ 0 := fun hc =>
      (not_le.mpr hk) (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff K p _).mp hc))
    rw [← Nat.cast_smul_eq_nsmul K] at h₁
    have h₂ := congrArg (fun y => (((k+1 : ℕ) : K)⁻¹) • y) h₁
    simpa only [inv_smul_smul₀ hn, smul_zero] using h₂

theorem sufficient (hp : 0 < p) {w v : Word} (he : Tests p N w v) :
    Same K N p w v := by
  intro R _ _ u d h hu hd
  apply sub_eq_zero.mp
  apply separate_columns K h _ (p-1) (by omega)
  intro i hi
  have hg := (CharP.natCast_eq_natCast K p).mpr (he i (by omega)).1
  rw [sub_mul,word_column h hp (hd hp.ne') hu,word_column h hp (hd hp.ne') hu,
    ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, sub_eq_zero]
  by_cases ha : Alive p N w i
  · rw [hg,(he i (by omega)).2 ha]
  rw [Alive,not_not] at ha
  rw [←hg,(CharP.cast_eq_zero_iff K p _).mpr ha, zero_smul,zero_smul]

theorem quotient_iff (hp : 0 < p) (h : p ∣ N) (w v : Word) :
    Same K N p w v ↔ Tests p N w v :=
  ⟨necessary K hp h,sufficient K hp⟩

theorem dual_iff (hp : 0 < p) (h : p ∣ N) (w v : Word) :
    Same K p N w v ↔ Tests p N (dual w) (dual v) := by
  rw [← quotient_iff K hp h]
  exact ⟨swap_same,fun e => by simpa only [dual_dual] using swap_same e⟩

end WeylWalk
