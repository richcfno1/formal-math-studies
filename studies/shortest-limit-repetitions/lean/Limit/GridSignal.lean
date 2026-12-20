import Std
/-!
A periodic binary signal with period 9^j. Positions equal to 7 mod 8 are
unavailable because of carries. A disagreement can always avoid them.
-/
namespace Grid

def radix (u : Nat) := 4^(u+3)

def span (u s : Nat) := (if u = 0 then 4 else 9) * s

def bit (x : Nat) : Nat :=
  if x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 8 then 1 else 0

def signal : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, x => if x%9 = 0 then signal j (x/9) else bit (x%9)

theorem bit_bound (j i : Nat) : signal j i ≤ 1 := by
  induction j generalizing i with
  | zero => simp [signal]
  | succ j ih =>
    rw [signal]
    split
    · exact ih _
    · unfold bit; split <;> decide

theorem signal_period (j i t : Nat) :
    signal j (i + 9^j*t) = signal j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 9, Nat.mul_assoc, signal, signal,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih]

private def hit (r h d t : Nat) : Bool :=
  (h+t)%8 != 7 && (r+t)%9 != 0 && (r+t+d)%9 != 0 &&
  bit ((r+t)%9) != bit ((r+t+d)%9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ r : Fin 9, ∀ h : Fin 8,
    (List.range 4).any (hit r h 2) = true ∧
    (List.range 8).any (hit r h 4) = true ∧
    ∀ d : Fin 9, d.val ≠ 0 → (List.range 9).any (hit r h d) = true := by
  decide +kernel

private theorem mod9 (s : Nat) (ns : s%9 ≠ 0) (u : Nat) : (2*radix u*s)%9 ≠ 0 := by
  induction u with
  | zero => change (128*s)%9 ≠ 0; omega
  | succ u ih =>
    have eq : 2 * radix (u+1) * s = 4 * (2 * radix u * s) := by
      unfold radix
      rw [show u+1+3 = u+3+1 from rfl, Nat.pow_succ]; ac_rfl
    rw [eq]; omega

private theorem first_hit (u i s : Nat) (ns : s%9 ≠ 0) :
    ∃ t, t < span u s ∧ hit (i%9) (i%8) ((2*radix u*s)%9) t = true := by
  have T := table ⟨i%9, by omega⟩ ⟨i%8, by omega⟩
  have lift (b : Nat) (hb : b ≤ span u s)
      (ht : (List.range b).any (hit (i%9) (i%8) ((2*radix u*s)%9)) = true) :
      ∃ t, t < span u s ∧ hit (i%9) (i%8) ((2*radix u*s)%9) t = true := by
    obtain ⟨t, mt, e⟩ := List.any_eq_true.mp ht
    exact ⟨t, Nat.lt_of_lt_of_le (List.mem_range.mp mt) hb, e⟩
  by_cases big : 9 ≤ span u s
  · exact lift 9 big (T.2.2 ⟨_,Nat.mod_lt _ (by decide)⟩ (mod9 s ns u))
  · unfold span at big
    split at big
    · have uz : u = 0 := by assumption
      subst u
      rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
      · exact lift 4 (by decide) T.1
      · exact lift 8 (by decide) T.2.1
    · omega

private theorem nonzero_case (u j s i : Nat) (ns : s%9 ≠ 0) :
    ∃ t, t < span u s ∧ (i+t)%8 ≠ 7 ∧
      signal (j+1) (i+t+2*radix u*s) ≠ signal (j+1) (i+t) := by
  obtain ⟨t,lt,h⟩ := first_hit u i s ns
  simp only [hit, Bool.and_eq_true, bne_iff_ne, Nat.mod_add_mod,
    Nat.add_mod_mod] at h
  rw [show (i%9+t+2*radix u*s)%9 = (i+t+2*radix u*s)%9 by omega] at h
  exact ⟨t,lt,h.1.1.1,by rw [signal, ite_eq_right h.1.2, signal, ite_eq_right h.1.1.2]; exact Ne.symm h.2⟩

theorem signal_diff (u j s i : Nat) (hs : 0 < s) (sj : s < 9^j) :
    ∃ t, t < span u s ∧ (i+t)%8 ≠ 7 ∧
      signal j (i+t+2*radix u*s) ≠ signal j (i+t) := by
  induction j generalizing s i with
  | zero => simp only [Nat.pow_zero] at sj; omega
  | succ j ih =>
    by_cases h : s%9 = 0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero h
      rw [Nat.pow_succ] at sj
      obtain ⟨t,lt,av,diff⟩ := ih v ((i+8)/9) (by omega) (by omega)
      have sp : span u (9*v) = 9 * span u v := by unfold span; ac_rfl
      let a := (i+8)/9 + t
      refine ⟨9*a-i,by rw [sp]; unfold a; omega,?_,?_⟩
      · unfold a; omega
      · have ii : i+(9*a-i) = 9*a := by unfold a; omega
        rw [ii, show 9*a+2*radix u*(9*v) = 9*(a+2*radix u*v) by
          rw [Nat.mul_add 9 a]; congr 1; ac_rfl]
        simp only [signal, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
        exact diff
    · exact nonzero_case u j s i h

end Grid
