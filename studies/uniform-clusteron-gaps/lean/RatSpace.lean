import Mixture
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Coprime.Lemmas

open Finset
namespace Clusteron
noncomputable section

abbrev K := RatFunc ℚ
abbrev P := Polynomial ℚ
abbrev embed : P →+* K := algebraMap P K
abbrev scalar : ℚ →+* K := RatFunc.C

def factor (k : ℤ) : P := Polynomial.X + Polynomial.C (k:ℚ)
def lin (k : ℤ) : K := embed (factor k)
def w (y a : ℤ) : K := (lin (y+a))⁻¹

theorem embed_inj : Function.Injective embed := RatFunc.algebraMap_injective ℚ

theorem embed_ne {f : P} (h : f ≠ 0) : embed f ≠ 0 := fun he =>
  h (embed_inj (he.trans (map_zero embed).symm))

theorem factor_ne (k : ℤ) : factor k ≠ 0 := Polynomial.X_add_C_ne_zero _

theorem lin_ne (k : ℤ) : lin k ≠ 0 := embed_ne (factor_ne _)

theorem embed_C (a : ℚ) : embed (Polynomial.C a) = scalar a :=
  RatFunc.algebraMap_C _

theorem lin_sub (a b : ℤ) : lin a - lin b = (a:K) - (b:K) := by
  simp only [lin,factor,map_add,map_intCast]
  ring

theorem lin_shift (y k : ℤ) : lin y - lin (y+k) = scalar (-(k:ℚ)) := by
  rw [lin_sub,map_neg,map_intCast]
  push_cast
  ring

theorem resolvent (y : ℤ) : Resolvent (w y) := by
  refine ⟨fun a => inv_ne_zero (lin_ne _),?_⟩
  intro a b
  unfold w
  have ha := lin_ne (y+a)
  have hb := lin_ne (y+b)
  field_simp
  have h := lin_sub (y+b) (y+a)
  push_cast at h
  exact h.trans (by ring)

def atom (n : ℕ) (d : ℤ) (r : ℕ) : K :=
  ((lin d)⁻¹)^r * ((lin (d-1))⁻¹)^(n-r)

def A (n : ℕ) (y : ℤ) : K :=
  ∏ i ∈ range (n-1), (lin (y+(i:ℤ)))⁻¹

theorem flat_resolution {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    potential (w y) n flat = mix scalar n flat (fun d r => atom n (y+d) r) := by
  rw [mixture scalar (resolvent y) (valid_flat hn)]
  simp only [kernel,w,atom,← add_sub_assoc]

theorem A_diff {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    A n y - A n (y+1) = ((n-1:ℕ):K) * potential (w y) n flat := by
  have h1 : potential (w y) n flat * lin (y+↑(n-1)) = A n y := by
    unfold potential w flat A
    rw [show range n = range ((n-1)+1) by rw [Nat.sub_add_cancel (by omega)],
      prod_range_succ,mul_assoc,inv_mul_cancel₀ (lin_ne _),mul_one]
  have h2 : potential (w y) n flat * lin y = A n (y+1) := by
    unfold potential w flat A
    rw [show range n = range ((n-1)+1) by rw [Nat.sub_add_cancel (by omega)],
      prod_range_succ',mul_assoc,Nat.cast_zero,add_zero,inv_mul_cancel₀ (lin_ne _),mul_one]
    exact prod_congr rfl fun i _ => by rw [Nat.cast_add,Nat.cast_one];congr 2;omega
  rw [← h1,← h2,← mul_sub,lin_sub,Int.cast_add,Int.cast_natCast]
  ring

end
end Clusteron
