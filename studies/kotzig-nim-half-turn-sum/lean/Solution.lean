import Geometry
import Losing

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {a b n c g A B : ℕ}

theorem odd_case [NeZero n] (hn : n = 2*(g*c)) (hg : 0 < g)
    (hcop : Nat.Coprime A B) (hc : c=A+B) (hl : 2 ≤ c)
    (hw : (c%4=1 ∧ A%2=1) ∨ (c%4=3 ∧ A%2=0)) :
    wins (Eab (g*A) (g*B)) (↑(g*A) : ZMod n) (univ.erase 0) := by
  have p : Nat.gcd c A = 1 := by rw [hc,Nat.gcd_self_add_left,hcop.symm.gcd_eq_one]
  have q : Nat.gcd c B = 1 := by rw [hc,Nat.gcd_add_self_left,hcop.gcd_eq_one]
  have L := ladder 0 hn hg p hc hl
  have h0 : coord (0 : ZMod n) (g*A) (g*c) 0 false = 0 := by simp [coord]
  have h1 : coord (0 : ZMod n) (g*A) (g*c) 1 false = ↑(g*A) := by simp [coord]
  rw [← h0,← h1]
  by_cases h3 : c = 3
  · have h : twist A = false := by simp [twist,show A%2=0 by omega]
    rw [h3,h] at L
    rw [h3]; exact opening_three L
  have hl' : 5 ≤ c := by omega
  have R := ladder (↑(g*A) : ZMod n) hn hg q (B:=A) (by omega) hl
  rw [swap (n:=n) (g*B) (g*A)] at R
  have h : (c%4=1 ∧ twist A=true) ∨ (c%4=3 ∧ twist A=false) := by simp [twist]; omega
  have u : (↑(g*A) : ZMod n)+↑(g*B)=↑(g*c) := by rw [← Nat.cast_add, ← Nat.mul_add,hc]
  apply opening L hl' h R
  · rw [h0]
    have hh := (antipode (Nat.mul_pos hg (by omega : 0<c)) hn).2
    simp [coord,-Nat.cast_mul,u,hh]
  · simp [coord]
  · simp [coord,-Nat.cast_mul,u]


def chosen (A c : ℕ) : Prop :=
  c%2=0 ∨ (c%4=1 ∧ A%2=1) ∨ (c%4=3 ∧ A%2=0)

theorem normalized [NeZero n] (hn : n=2*(g*c)) (hg : 0 < g)
    (hcop : Nat.Coprime A B) (hc : c=A+B) (hl : 2 ≤ c) :
    wins (Eab (g*A) (g*B)) (↑(g*A) : ZMod n) (univ.erase 0) ↔ chosen A c := by
  unfold chosen
  by_cases he : c%2=0
  · have h : ¬ (2 ∣ A ∧ 2 ∣ B) := by
      intro t
      have := Nat.dvd_gcd t.1 t.2
      rw [hcop.gcd_eq_one] at this
      omega
    exact iff_of_true (even_case hn hg (by omega) (by omega)) (.inl he)
  by_cases hw : (c%4=1 ∧ A%2=1) ∨ (c%4=3 ∧ A%2=0)
  · exact iff_of_true (odd_case hn hg hcop hc hl hw) (.inr hw)
  apply iff_of_false _ (by omega)
  have p : Nat.gcd c A = 1 := by rw [hc,Nat.gcd_self_add_left,hcop.symm.gcd_eq_one]
  have L := ladder 0 hn hg p hc hl
  have h0 : coord (0 : ZMod n) (g*A) (g*c) 0 false = 0 := by simp [coord]
  have h1 : coord (0 : ZMod n) (g*A) (g*c) 1 false = ↑(g*A) := by simp [coord]
  rw [← h0,← h1]
  by_cases h3 : c = 3
  · have h : twist A = true := by simp [twist]; omega
    rw [h3,h] at L
    rw [h3]; exact bad_three L
  exact bad_opening L (by omega) (by simp [twist]; omega)

/-- Necessity and sufficiency for a specified clockwise distance to win. -/
theorem openings [NeZero n] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n = 2*(a+b)) :
    wins (Eab a b) (↑a : ZMod n) (univ.erase 0) ↔
      chosen (a / a.gcd b) (a / a.gcd b+b / a.gcd b) := by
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

theorem generalized [NeZero n] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n = 2*(a+b)) : ¬ Gamma a b n := by
  have h1 := openings a b ha hb hn
  have h2 := openings b a hb ha (n:=n) (by omega)
  rw [swap (n:=n) b a, Nat.gcd_comm b a] at h2
  have e : Targets (Eab a b) (0 : ZMod n) ↑a ↑b := by intro y; simp [Eab]
  unfold Gamma start
  rw [options e,h1,h2]
  unfold chosen
  omega

/-- Tan and Ward, INTEGERS 14 (2014), G6, Conjecture 4.11. -/
theorem conjecture411 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    letI : NeZero (2*(a+b)) := ⟨by omega⟩
    ¬ Gamma a b (2*(a+b)) := by
  let _ : NeZero (2*(a+b)) := ⟨by omega⟩
  exact generalized a b ha hb rfl

end
end HalfTurn
