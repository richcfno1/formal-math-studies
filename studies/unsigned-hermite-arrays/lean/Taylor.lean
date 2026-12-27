import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}

abbrev Station := Multiset ℝ
abbrev Signal := ℝ[X]

def muted (s : Station) (p : Signal) :=
  ∀ a : ℝ, ∀ k < s.count a, (taylor a p).coeff k = 0

def reads (s : Station) (p q : Signal) := muted s (p-q) ∨ muted s (p+q)

def orbit (p q : Signal) := p = q ∨ p = -q

theorem transport (e : Signal ≃ₐ[ℝ] Signal) (p q : Signal) :
    e p ∣ e q ↔ p ∣ q := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨e.symm r,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply,h]
  rintro ⟨r,rfl⟩
  exact ⟨e r,map_mul e p r⟩

theorem shifted (a : ℝ) (n : ℕ) (p : Signal) :
    X^n ∣ taylor a p ↔ (X-C a)^n ∣ p := by
  have h := transport (taylorEquiv a) ((X-C a)^n) p
  rw [map_pow,show taylorEquiv a (X-C a) = X from taylor_X_sub_C a] at h
  exact h

theorem vanish (s : Station) (p : Signal) (hp : p ≠ 0) :
    muted s p ↔ s ≤ p.roots := by
  unfold muted
  rw [Multiset.le_iff_count]
  refine forall_congr' fun a => ?_
  rw [← X_pow_dvd_iff,count_roots,le_rootMultiplicity_iff hp]
  exact shifted a _ p

theorem interpretation (s : Station) (p q : Signal) :
    reads s p q ↔
    (∀ a : ℝ, ∀ k < s.count a, (taylor a p).coeff k = (taylor a q).coeff k) ∨
    (∀ a : ℝ, ∀ k < s.count a, (taylor a p).coeff k = -(taylor a q).coeff k) := by
  simp only [reads,muted,map_sub,map_add,coeff_sub,coeff_add,sub_eq_zero,add_eq_zero_iff_eq_neg]

def kernel (s : Station) : Signal := (s.map fun x => X - C x).prod

theorem exact_degree (s : Station) : (kernel s).natDegree = s.card :=
  natDegree_multiset_prod_X_sub_C_eq_card s

theorem full_roots (s : Station) : (kernel s).roots = s :=
  roots_multiset_prod_X_sub_C s

theorem live (s : Station) : kernel s ≠ 0 := (monic_multisetProd_X_sub_C s).ne_zero

theorem two_copies (s : Station) (p : Signal) (h : muted s p) : muted s (p+p) := by
  intro a k hk
  rw [map_add,coeff_add,h a k hk,zero_add]

theorem double_zero {p : Signal} (h : p+p = 0) : p = 0 := by
  ext k
  have he := congrArg (fun z : Signal => z.coeff k) h
  simp only [coeff_add,coeff_zero] at he ⊢
  linarith

theorem different {u v : Signal} (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ orbit (u+v) (v-u) := by
  rintro (h|h)
  · apply hu
    apply double_zero
    calc
      u + u = u+v-(v-u) := by abel
      _ = 0 := sub_eq_zero.mpr h
  apply hv
  apply double_zero
  calc
    v + v = u+v+(v-u) := by abel
    _ = 0 := add_eq_zero_iff_eq_neg.mpr h

end Herald
