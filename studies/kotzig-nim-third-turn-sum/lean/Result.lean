import Rows

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

variable {n a b g c A B : ℕ}

def chosen (A B : ℕ) : Prop :=
  (A+B)%2=0 ∨ twist A B = 1

theorem normalized [NeZero n] (hn : n=3*(g*c)) (hg : 0 < g)
    (hcop : Nat.Coprime A B) (hc : c=A+B) (hl : 2 ≤ c) :
    wins (Eab (g*A) (g*B)) (↑(g*A) : ZMod n) (univ.erase 0) ↔ chosen A B := by
  by_cases h : c%2=0
  · have p : ¬ (2 ∣ A ∧ 2 ∣ B) := by
      intro t
      have := Nat.dvd_gcd t.1 t.2
      rw [hcop.gcd_eq_one] at this
      omega
    have e : n=2*(g*(3*(c/2))) := by
      have hh : c=2*(c/2) := by omega
      calc
        n = 3*(g*(2*(c/2))) := by rw [←hh,hn]
        _ = _ := by ring
    exact iff_of_true (paired e hg (by omega) (by omega)) (.inl (by omega))
  · have w := opening_iff (circuit hn hg hcop hc) (by omega) (by omega)
    rw [first_vertex,origin] at w
    exact w.trans (or_iff_right (show ¬ (A+B)%2=0 by omega)).symm

/-- The precise criterion for the specified opening, including non-coprime steps. -/
theorem openings [NeZero n] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n = 3*(a+b)) :
    wins (Eab a b) (↑a : ZMod n) (univ.erase 0) ↔
      chosen (a / a.gcd b) (b / a.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hA := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hB := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hl : 2 ≤ a/a.gcd b+b/a.gcd b := by
    have := Nat.div_pos (Nat.gcd_le_left b ha) hg
    have := Nat.div_pos (Nat.gcd_le_right a hb) hg
    omega
  have h := normalized (n:=n) (by rw [Nat.mul_add,hA,hB,hn]) hg hcop rfl hl
  rw [hA,hB] at h
  exact h

theorem losing_reduced :
    (¬ chosen A B ∧ ¬ chosen B A) ↔ (A+B)%2=1 ∧ A%3=B%3 := by
  have z : ∀ r : Hue, (r ≠ 1 ∧ -r ≠ 1) ↔ r = 0 := by decide
  have e : twist A B = 0 ↔ A%3=B%3 := by
    rw [twist,sub_eq_zero]
    exact ZMod.natCast_eq_natCast_iff A B 3
  rw [← e,← z,chosen,chosen,twist_swap, Nat.add_comm B A]
  by_cases h : (A+B)%2=0
  · simp [h]
  · simp [show (A+B)%2=1 by omega]

theorem classification [NeZero n] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n = 3*(a+b)) :
    Gamma a b n ↔
      (a/a.gcd b+b/a.gcd b)%2=1 ∧ (a/a.gcd b)%3=(b/a.gcd b)%3 := by
  have h1 := openings a b ha hb hn
  have h2 := openings b a hb ha (n:=n) (by omega)
  rw [swap (n:=n) b a, Nat.gcd_comm b a] at h2
  have e : Targets (Eab a b) (0 : ZMod n) ↑a ↑b := by intro y; simp [Eab]
  unfold Gamma start
  rw [options e,h1,h2,losing_reduced]

theorem distinct [NeZero n] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n = 3*(a+b)) (hd : a%3 ≠ b%3) : ¬ Gamma a b n := by
  intro h
  have t := ((classification a b ha hb hn).mp h).2
  have hm : a/a.gcd b ≡ b/a.gcd b [MOD 3] := t
  have e := hm.mul_left (a.gcd b)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)] at e
  exact hd e

/-- Tan and Ward, INTEGERS 14 (2014), G06, Conjecture 4.17. -/
theorem conjecture417 (a d : ℕ) (ha : 0 < a) (hd : ¬ 3 ∣ d) :
    letI : NeZero (3*(a+(a+d))) := ⟨by omega⟩
    ¬ Gamma a (a+d) (3*(a+(a+d))) := by
  let _ : NeZero (3*(a+(a+d))) := ⟨by omega⟩
  exact distinct a (a+d) ha (by omega) rfl (by omega)

end
end ThirdTurn
