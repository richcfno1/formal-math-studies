import Std

/-!
If every available length m permits all extensions q*m+k for 0 ≤ k ≤ m/d,
the attainable lengths eventually contain a ray. No table of initial lengths
is needed. At stage j the interval starting at B*q^j has width j*q^j.
-/

namespace Intermediate

theorem interval {P : Nat → Prop} {q d B : Nat}
    (hq : 2 ≤ q) (hB : d*q ≤ B) (initial : P B)
    (step : ∀ m k, P m → d*k ≤ m → P (q*m + k))
    (j t : Nat) (ht : t ≤ j*q^j) : P (B*q^j + t) := by
  induction j generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simpa [this] using initial
  | succ j ih =>
    let s := min (j*q^j) (t/q)
    have qs : q*s ≤ t := Nat.le_trans (Nat.mul_le_mul_left q (Nat.min_le_right _ _)) (Nat.mul_div_le t q)
    have rem : t-q*s ≤ q*q^j := by
      by_cases h : j*q^j ≤ t/q
      · have he : s = j*q^j := Nat.min_eq_left h
        rw [Nat.add_mul,Nat.one_mul,Nat.pow_succ',← Nat.mul_assoc,
          Nat.mul_comm j q,Nat.mul_assoc] at ht
        rw [he]
        omega
      · have he : s = t/q := Nat.min_eq_right (by omega)
        have pow : 0 < q^j := Nat.pow_pos (by omega)
        have h1 := Nat.mul_le_mul_left q (show 1 ≤ q^j from pow)
        rw [Nat.mul_one] at h1
        have h2 := Nat.div_add_mod t q
        have h3 := Nat.mod_lt t (show 0 < q by omega)
        rw [he]
        omega
    have hk : d*(t-q*s) ≤ B*q^j + s := by
      apply Nat.le_trans (Nat.mul_le_mul_left d rem)
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hB) (Nat.le_add_right _ _)
    have h := step _ _ (ih s (Nat.min_le_left _ _)) hk
    rw [Nat.mul_add,← Nat.mul_assoc q B,Nat.mul_comm q B,Nat.mul_assoc B q,
        Nat.add_assoc,Nat.add_sub_of_le qs,← Nat.pow_succ'] at h
    exact h

/-- A single sufficiently large seed plus variable length expansions suffices. -/
theorem cofinite {P : Nat → Prop} {q d B : Nat}
    (hq : 2 ≤ q) (hb : 0 < B) (hB : d*q ≤ B) (initial : P B)
    (step : ∀ m k, P m → d*k ≤ m → P (q*m + k)) :
    ∃ N, ∀ m, N ≤ m → P m := by
  let J := B*q
  refine ⟨B*q^J, ?_⟩
  intro m hm
  have cover (k : Nat) (ge : J ≤ k) (upper : m ≤ B*q^k) : P m := by
    induction k with
    | zero =>
      have : 0 < J := Nat.mul_pos hb (by omega)
      omega
    | succ k ih =>
      by_cases base : k < J
      · rw [show k+1 = J by omega] at upper
        rw [show m = B*q^J by omega]
        simpa using interval hq hB initial step J 0 (Nat.zero_le _)
      by_cases small : m ≤ B*q^k
      · exact ih (by omega) small
      rw [Nat.pow_succ',← Nat.mul_assoc] at upper
      have bound := Nat.le_trans upper (Nat.mul_le_mul_right (q^k) (show B*q ≤ k by omega))
      have h := interval hq hB initial step k (m-B*q^k) (by omega)
      rwa [Nat.add_sub_of_le (by omega : B*q^k ≤ m)] at h
  have grows (k : Nat) : k+1 ≤ q^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left (q^k) hq
      omega
  apply cover (m+J) (by omega)
  have := Nat.mul_le_mul_right (q^(m+J)) hb
  rw [Nat.one_mul] at this
  have := grows (m+J)
  omega

end Intermediate
