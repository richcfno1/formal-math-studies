import Balance

/-! # A three-step test for all powers -/
namespace Projective
open Finset
variable {I J : Type} {r s x : I → ℝ} {z y : J → ℝ} {a ε : ℝ}

theorem interior_pow (ha : Interior a) (n : ℕ) : Interior (a^(n+1)) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ]
    exact interior_mul ih ha

theorem sign_pow (h : ε = 1 ∨ ε = -1) (n : ℕ) : ε^n = 1 ∨ ε^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with e|e <;> rw [e] <;> rcases h with h|h <;> simp [h]

theorem split_exact {A : Matrix I J ℝ} (ha : Interior a) (hr : ∀ i, 0 < r i)
    (hz : ∀ j, 0 < z j) (hx : Split x) (hy : Split y)
    (e : ∀ i j, A i j = r i*z j*(1+a*x i*y j)) :
    Exact A a := by
  obtain ⟨h₁,⟨i,hi⟩,⟨j,hj⟩⟩ := hx
  obtain ⟨h₂,⟨k,hk⟩,⟨l,hl⟩⟩ := hy
  refine ⟨matrix_cap_of_split ha hr hz h₁ h₂ e, i,j,k,l,?_⟩
  rw [gap,e i l,e j k,e i k,e j l,hi,hj,hk,hl]
  ring

theorem orient (he : ε = 1 ∨ ε = -1) (hx : Split x) : Split (fun i => ε*x i) := by
  obtain ⟨hs,⟨i,hi⟩,⟨j,hj⟩⟩ := hx
  rcases he with rfl|rfl
  · simpa using (show Split x from ⟨hs,⟨i,hi⟩,⟨j,hj⟩⟩)
  · refine ⟨fun k => ?_,⟨j,by simp [hj]⟩,⟨i,by simp [hi]⟩⟩
    rcases hs k with e|e <;> simp [e]

variable [Fintype I] [DecidableEq I] {D : Matrix I I ℝ}

theorem power_entries (hx : Signs x) (hm : moment (link s r) x = 0)
    (e : ∀ i j, D i j = r i*s j*(1+ε*a*x i*x j)) (n : ℕ) (i j : I) :
    (D^(n+1)) i j = mass (link s r)^n*r i*s j*(1+(ε*a)^(n+1)*x i*x j) := by
  induction n generalizing i j with
  | zero => simp [e]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ = ∑ k, (mass (link s r)^n*r i)*link s r k*(1+(ε*a)^(n+1)*x i*x k)*
          (s j*(1+ε*a*x j*x k)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [ih,e k j,link]
        ring
      _ = _ := by rw [sign_sum hx hm]; ring

variable [Nonempty I]

theorem balanced_powers (ha : Interior a) (h : Balanced D a) (n : ℕ) :
    Exact (D^(n+1)) (a^(n+1)) := by
  obtain ⟨r,s,x,ε,hr,hs,hx,he,hm,hd⟩ := h
  have hp := mass_pos (link_pos hs hr)
  apply split_exact (interior_pow ha n) (fun i => mul_pos (pow_pos hp n) (hr i))
    hs hx (orient (sign_pow he (n+1)) hx)
  intro i j
  rw [power_entries hx.1 hm hd,mul_pow ε a]
  ring

theorem power_cap (ha : Interior a) (h : Cap D a) (n : ℕ) :
    Cap (D^(n+1)) (a^(n+1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ D, pow_succ a]
    exact product_cap (interior_pow ha n) ha ih h

theorem power_predecessor (ha : Interior a) (h : Cap D a) (n : ℕ)
    (he : Exact (D^(n+2)) (a^(n+2))) : Exact (D^(n+1)) (a^(n+1)) := by
  rw [pow_succ D, pow_succ a, exact_product_iff (interior_pow ha n) ha (power_cap ha h n) h] at he
  obtain ⟨i,j,_,_,_,_,_,_,_,hf,_,⟨_,⟨k,hk⟩,⟨l,hl⟩⟩,_⟩ := he
  exact ⟨power_cap ha h n,i,j,k,l,corner_rows hf hk hl⟩

theorem cube_forces_balance (ha : Interior a) (h : Cap D a)
    (he : Exact (D^3) (a^3)) : Balanced D a := by
  rw [show D^3 = D*(D*D) by rw [pow_succ',sq],
      show a^3 = a*(a*a) by ring, exact_triple_iff ha ha ha h h h] at he
  exact coherent_balanced ha he

theorem test_iff (ha : Interior a) (h : Cap D a) (m : ℕ) :
    tau (D^(m+3)) = a^(m+3) ↔ Balanced D a := by
  have to_cube (n : ℕ) : Exact (D^(n+3)) (a^(n+3)) → Exact (D^3) (a^3) := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun e => ih (power_predecessor ha h (n+2) e)
  constructor
  · intro e
    have hp := (power_cap ha h (m+2)).1
    exact cube_forces_balance ha h (to_cube m (e ▸ tau_exact hp))
  · intro hb
    exact exact_unique (tau_exact (power_cap ha h (m+2)).1) (balanced_powers ha hb (m+2))

/-- Equality at any one exponent at least three is equivalent to
multiplicativity throughout the positive powers. -/
theorem all_or_strict (h : Positive D) (ht : 0 < tau D) (m : ℕ) :
    tau (D^(m+3)) = tau D^(m+3) ↔ ∀ n : ℕ, tau (D^(n+1)) = tau D^(n+1) := by
  have hp := (tau_exact h).1
  have ha : Interior (tau D) := ⟨ht,hp.2.2.1⟩
  refine ⟨fun e n => ?_,fun e => e (m+2)⟩
  exact exact_unique (tau_exact (power_cap ha hp n).1)
    (balanced_powers ha ((test_iff ha hp m).mp e) n)

end Projective
