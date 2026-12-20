import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace Twos
open scoped Classical

/-- Exact cost, with no constants except 2 and no sharing of subexpressions. -/
inductive Build : ℕ → ℕ → Prop
  | two : Build 2 1
  | add {a b i j} : Build a i → Build b j → Build (a+b) (i+j)
  | mul {a b i j} : Build a i → Build b j → Build (a*b) (i+j)

def cost (x : ℕ) : ℕ :=
  if h : ∃ c, Build x c then Nat.find h else 0

variable {a b i j x c h : ℕ}

theorem Build.lower (e : Build x c) : 2 ≤ x ∧ 1 ≤ c ∧ 2 ∣ x := by
  induction e with
  | two => decide
  | add _ _ ha hb => exact ⟨by omega,by omega,dvd_add ha.2.2 hb.2.2⟩
  | mul _ _ ha hb =>
    exact ⟨by nlinarith [ha.1,hb.1],by omega,dvd_mul_of_dvd_left ha.2.2 _⟩

theorem Build.upper (e : Build x c) : x ≤ 2^c := by
  induction e with
  | two => decide
  | @add a b i j ea eb ha hb =>
    obtain ⟨hu,_,_⟩ := ea.lower
    obtain ⟨hv,_,_⟩ := eb.lower
    rw [pow_add]
    exact le_trans (by nlinarith : a+b ≤ a*b) (Nat.mul_le_mul ha hb)
  | mul _ _ ha hb => rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem by_twos (n : ℕ) : Build (2*(n+1)) (n+1) := by
  induction n with
  | zero => exact .two
  | succ n ih => rw [Nat.mul_succ]; exact ih.add .two

theorem even_build (hx : 2 ≤ x) (hd : 2 ∣ x) : Build x (cost x) := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨n,rfl⟩ : ∃ n, u=n+1 := ⟨u-1,by omega⟩
  rw [hu]
  have he : ∃ c, Build (2*(n+1)) c := ⟨_,by_twos n⟩
  rw [cost,dite_eq_left he]; exact Nat.find_spec he

theorem Build.cost_le (e : Build x c) : cost x ≤ c := by
  have he : ∃ d, Build x d := ⟨_,e⟩
  rw [cost,dite_eq_left he]; exact Nat.find_min' he e

theorem Build.optimal (e : Build x c) : Build x (cost x) := even_build e.lower.1 e.lower.2.2

theorem Build.scale (e : Build x c) (m : ℕ) : Build (2^m*x) (m+c) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',mul_assoc,show m+1+c=1+(m+c) by omega]
    exact Build.two.mul ih

theorem shifted (q m : ℕ) (hq : 0 < q) : Build (2^(m+1)*q) (m+q) := by
  obtain ⟨r,rfl⟩ : ∃ r, q=r+1 := ⟨q-1,by omega⟩
  rw [pow_succ,mul_assoc]
  exact (by_twos r).scale m

theorem two_pow (m : ℕ) : Build (2^(m+1)) (m+1) := by
  simpa only [pow_succ] using Build.two.scale m

theorem pow_optimal (m : ℕ) : cost (2^(m+1)) = m+1 := by
  have e := two_pow m
  exact le_antisymm e.cost_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e.optimal.upper)

end Twos
