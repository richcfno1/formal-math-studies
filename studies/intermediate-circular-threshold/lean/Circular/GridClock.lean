import Circular.GridSignal
import Circular.GridSpec

/-!
The first clock advances at every step. The middle clocks omit one step
out of each block of 4^t, with alternating offsets. Their phases recover
a batch number modulo M = 4^(m-1). The last clock encodes a binary
signal of period 9^j on its odd positions, except at possible carries.
-/
namespace Grid

private theorem sixteen (u : Nat) : 16 ∣ radix u :=
  Nat.pow_dvd_pow 4 (show 2 ≤ u+3 by omega)

private theorem radpos (u : Nat) : 0 < radix u := Nat.pow_pos (by decide)

private theorem mult16 (u q : Nat) : (radix u*q)%16 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (sixteen u) (Nat.dvd_mul_right _ q))

private theorem size (u : Nat) :
    (if u = 0 then 4 else 9) * (6*(u+4)+7) ≤ 2 * radix u := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show radix (u+1) = radix u * 4 by unfold radix; rw [Nat.pow_succ]]
    split at ih <;> simp only [Nat.succ_ne_zero, ↓reduceIte] <;> omega

private def bias (u t : Nat) : Nat := (u+2-t)%2

private def middle (u t k : Nat) : Nat := (k + 3*((k+bias u t)/4^t))%4

private def extra (u j k : Nat) : Nat :=
  if k%2 = 0 then 0
  else if k%16 = 15 then (if (k+1)%radix u = 0 then 1 else 0)
  else signal j (k/2)

private def last (u j k : Nat) : Nat :=
  (k/2 + k/radix u + extra u j k)%4

private def phase (u j k t : Nat) : Nat :=
  if t = 0 then k%4 else if t ≤ u+2 then middle u t k else last u j k

private theorem middle_step (u t k : Nat) :
    middle u t (k+1) = middle u t k ∨
    middle u t (k+1) = (middle u t k + 1)%4 := by
  unfold middle
  rw [show k+1+bias u t = k+bias u t+1 by omega, Nat.succ_div]
  split <;> omega

private theorem paused (u t k : Nat)
    (ht : t ≤ u+2) (j : Nat) (he : phase u j (k+1) t = phase u j k t) :
    1 ≤ t ∧ 4^t ∣ k+bias u t+1 := by
  by_cases hz : t = 0
  · simp only [phase, hz, ite_true] at he
    omega
  simp only [phase, hz, ht, ite_true, ite_false, middle] at he
  rw [show k+1+bias u t = k+bias u t+1 by omega, Nat.succ_div] at he
  split at he <;> omega

private theorem last_step (u j k : Nat) :
    last u j (k+1) = last u j k ∨ last u j (k+1) = (last u j k + 1)%4 := by
  unfold last extra
  rw [Nat.succ_div (b := radix u)]
  by_cases hc : radix u ∣ k+1
  · have h16 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (sixteen u) hc)
    rw [ite_eq_left hc, ite_eq_left (show (k+1)%2=0 by omega), ite_eq_right (show k%2≠0 by omega),
      ite_eq_left (show k%16=15 by omega), ite_eq_left (Nat.mod_eq_zero_of_dvd hc)]
    omega
  · rw [ite_eq_right hc]
    have h1 := bit_bound j (k/2)
    have h2 := bit_bound j ((k+1)/2)
    split <;> split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> omega

private theorem last_unpaused (u j k : Nat) (h16 : (k+1)%16 = 0) :
    last u j (k+1) ≠ last u j k := by
  unfold last extra
  rw [Nat.succ_div (b := radix u), ite_eq_left (show (k+1)%2=0 by omega),
    ite_eq_right (show k%2≠0 by omega), ite_eq_left (show k%16=15 by omega)]
  by_cases hc : radix u ∣ k+1
  · rw [ite_eq_left hc, ite_eq_left (Nat.mod_eq_zero_of_dvd hc)]
    omega
  · rw [ite_eq_right hc, ite_eq_right (mt Nat.dvd_of_mod_eq_zero hc)]
    omega

private theorem next (u j k t : Nat) (ht : t+1 < u+4) :
    phase u j (k+1) t ≠ phase u j k t ∨
    phase u j (k+1) (t+1) ≠ phase u j k (t+1) := by
  by_cases he : phase u j (k+1) t = phase u j k t
  · right
    obtain ⟨h1,h2⟩ := paused u t k (by omega) j he
    by_cases hs : t+1 ≤ u+2
    · intro eq
      obtain ⟨h3,h4⟩ := paused u (t+1) k hs j eq
      have a := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 4 h1) h2)
      have b := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 4 h3) h4)
      simp only [bias, Nat.pow_one] at a b
      omega
    · have tt : t = u+2 := by omega
      have h16 := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.pow_dvd_pow 4 (show 2 ≤ t by omega)) h2)
      simp only [bias, tt, Nat.sub_self, Nat.zero_mod, Nat.add_zero] at h16
      simp only [phase, Nat.succ_ne_zero, hs, ite_false]
      exact last_unpaused u j k h16
  · exact .inl he


/-- A shift divisible by 4^t shifts middle clock t by three times
its quotient, modulo four. -/
private theorem middle_add (u t k q : Nat) (ht : 1 ≤ t) :
    middle u t (k+4^t*q) = (middle u t k + 3*q)%4 := by
  have h4 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow 4 ht) (Nat.dvd_mul_right _ q))
  rw [Nat.pow_one] at h4
  unfold middle
  rw [show k+4^t*q+bias u t = k+bias u t+4^t*q by omega,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 4))]
  omega

private theorem recover (u j k d : Nat)
    (eq : ∀ t, t < u+4 → phase u j (k+d) t = phase u j k t) :
    radix u ∣ d := by
  suffices aux : ∀ n, n ≤ u+2 → 4^(n+1) ∣ d from aux (u+2) (Nat.le_refl _)
  intro n hn
  induction n with
  | zero =>
    have e := eq 0 (by omega)
    simp only [phase, ite_true] at e
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_one]
    omega
  | succ n ih =>
    obtain ⟨q,rfl⟩ := ih (by omega)
    have e := eq (n+1) (by omega)
    simp only [phase, Nat.succ_ne_zero, hn, ite_false, ite_true] at e
    rw [middle_add _ _ _ _ (by omega)] at e
    rw [Nat.pow_succ 4 (n+1)]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))

private theorem last_add (u j k q : Nat) :
    last u j (k+radix u*q) =
      (k/2 + k/radix u + q + extra u j (k+radix u*q))%4 := by
  have hm := mult16 u q
  unfold last
  rw [Nat.add_mul_div_left _ _ (radpos u)]
  omega

private theorem extra_period (u j k : Nat) :
    extra u j (k+4*radix u*9^j) = extra u j k := by
  have hm : (4*radix u*9^j)%16 = 0 := by
    rw [show 4*radix u*9^j = radix u*(4*9^j) by ac_rfl]
    exact mult16 u _
  have eq : (k+4*radix u*9^j+1)%radix u = (k+1)%radix u := by
    rw [show k+4*radix u*9^j+1 = k+1+radix u*(4*9^j) by ac_rfl,
        Nat.add_mul_mod_self_left]
  have hs : signal j ((k+4*radix u*9^j)/2) = signal j (k/2) := by
    rw [show (k+4*radix u*9^j)/2 = k/2 + 9^j*(2*radix u) by
      rw [Nat.mul_comm (9^j), Nat.mul_assoc 2, Nat.mul_assoc 4]; omega]
    exact signal_period j (k/2) _
  unfold extra
  rw [show (k+4*radix u*9^j)%2 = k%2 by omega,
      show (k+4*radix u*9^j)%16 = k%16 by omega, eq, hs]

private theorem periodic (u j k t : Nat) :
    phase u j (k+4*radix u*9^j) t = phase u j k t := by
  unfold phase
  split
  · rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · split
    · rename_i h₀ h
      have hd : 4^(t+1) ∣ 4*radix u*9^j :=
        Nat.dvd_trans (Nat.pow_dvd_pow 4 (show t+1 ≤ u+3 by omega))
          (show radix u ∣ 4*radix u*9^j by
            rw [Nat.mul_comm 4, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
      obtain ⟨q,eq⟩ := hd
      rw [eq,Nat.pow_succ,Nat.mul_assoc,middle_add _ _ _ _ (by omega)]
      unfold middle
      omega
    · have q : 4*radix u*9^j = radix u*(4*9^j) := by ac_rfl
      rw [q,last_add,← q,extra_period]
      unfold last
      omega


private theorem even_eq (u j k q : Nat) (hk : k%2 = 0)
    (eq : last u j (k+radix u*q) = last u j k) : 4 ∣ q := by
  have hm := mult16 u q
  rw [last_add] at eq
  simp only [last, extra, hk, show (k+radix u*q)%2=0 by omega, ite_true] at eq
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem odd_eq (u j i s : Nat) (hi : i%8 ≠ 7)
    (eq : last u j (2*i+1+4*radix u*s) = last u j (2*i+1)) :
    signal j (i+2*radix u*s) = signal j i := by
  have hq : 4*radix u*s = radix u*(4*s) := by ac_rfl
  have hm : (4*radix u*s)%16 = 0 := by rw [hq]; exact mult16 u _
  rw [hq,last_add,← hq] at eq
  have hd : (2*i+1+4*radix u*s)/2 = i+2*radix u*s := by
    rw [Nat.mul_assoc 4,Nat.mul_assoc 2 (radix u)]; omega
  simp only [last, extra, show (2*i+1)%2≠0 by omega,
    show (2*i+1)%16≠15 by omega, show (2*i+1+4*radix u*s)%2≠0 by omega,
    show (2*i+1+4*radix u*s)%16≠15 by omega, ite_false,
    hd,show (2*i+1)/2=i by omega] at eq
  have a := bit_bound j i
  have b := bit_bound j (i+2*radix u*s)
  omega

private theorem window (u s A : Nat) (apos : 0 < A)
    (hsz : (if u=0 then 4 else 9)*A ≤ 2*radix u) :
    2 * span u s ≤ (4 * radix u * s) / A := by
  apply (Nat.le_div_iff_mul_le apos).mpr
  calc
    _ = 2 * (((if u=0 then 4 else 9)*A)*s) := by unfold span; ac_rfl
    _ ≤ 2 * ((2*radix u)*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsz)
    _ = 4*radix u*s := by rw [Nat.mul_assoc 2 (radix u), Nat.mul_assoc 4]; omega

private theorem avoid (u j A k d : Nat) (apos : 0 < A) (ah : A ≤ 6*(u+4)+7)
    (dp : 0 < d) (dl : d < 4*radix u*9^j)
    (eq : ∀ i, i < max 1 (d/A) → ∀ t, t < u+4 →
      phase u j (k+i+d) t = phase u j (k+i) t) : False := by
  have hsz := Nat.le_trans (Nat.mul_le_mul_left _ ah) (size u)
  have hd := recover u j k d (eq 0 (by omega))
  have h2 : 2 ≤ d/A := by
    have hm := Nat.le_of_dvd dp hd
    apply (Nat.le_div_iff_mul_le apos).mpr
    split at hsz <;> omega
  have atLast (i : Nat) (hi : i < d/A) :
      last u j (k+i+d) = last u j (k+i) := by
    have e := eq i (by omega) (u+3) (by omega)
    simp only [phase, Nat.succ_ne_zero, show ¬ u+3 ≤ u+2 by omega, ite_false] at e
    exact e
  have hd4 : 4*radix u ∣ d := by
    obtain ⟨q,rfl⟩ := hd
    rw [Nat.mul_comm]
    apply Nat.mul_dvd_mul_left
    exact even_eq u j (k+k%2) q (by omega) (atLast (k%2) (by omega))
  obtain ⟨s, rfl⟩ := hd4
  have spos : 0 < s := Nat.pos_of_ne_zero (fun e => by simp [e] at dp)
  have sl := Nat.lt_of_mul_lt_mul_left dl
  have hw := window u s A apos hsz
  obtain ⟨t,lt,hi,diff⟩ := signal_diff u j s (k/2) spos sl
  have e := atLast (2*(k/2+t)+1-k) (by omega)
  rw [show k+(2*(k/2+t)+1-k) = 2*(k/2+t)+1 by omega] at e
  exact diff (odd_eq u j _ s hi e)


private def makeClock (u j A : Nat) (apos : 0 < A) (ah : A ≤ 6*(u+4)+7) :
    Clock (u+4) A (4*radix u*9^j) where
  c := phase u j
  per := fun k t _ => periodic u j k t
  small := by
    intro k t _
    unfold phase middle last
    split
    · omega
    · split <;> omega
  step := by
    intro k t _
    unfold phase
    split
    · right; omega
    · split
      · exact middle_step u t k
      · exact last_step u j k
  first := by intro k; simp [phase]
  next := next u j
  avoid := fun k d => avoid u j A k d apos ah

/-- Arbitrarily large clock periods for each admissible shape. -/
theorem clocks (m A h : Nat) (sh : Shape m A h) (N : Nat) :
    ∃ K, N ≤ K ∧ Nonempty (Clock m A K) := by
  have hm := sh.min
  obtain ⟨u,rfl⟩ : ∃ u, m = u+4 := ⟨m-4,by omega⟩
  have apos : 0 < A := by have := sh.low; omega
  refine ⟨4*radix u*9^N, ?_, ⟨makeClock u N A apos sh.high⟩⟩
  have h9 : N < 9^N := Nat.lt_pow_self (by decide)
  have h4 : 1 ≤ 4*radix u := by have := radpos u; omega
  have hle := Nat.mul_le_mul_right (9^N) h4
  omega

end Grid
