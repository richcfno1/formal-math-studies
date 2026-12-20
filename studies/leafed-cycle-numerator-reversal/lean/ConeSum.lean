import Filter

noncomputable section
namespace Leaf
open Polynomial Finset

def series (n : ℕ) (q : ℂ) (p : Points n) : ℂ := q^(p.1 0).toNat

variable {n : ℕ} {z q : ℂ}

theorem vectors_sum (h : 0 < n) (e : IsPrimitiveRoot z n) (b : ‖q‖ < 1) :
    HasSum (fun c : Vectors n => q^(mass c.1))
      ((∑ a ∈ range n, (bin n z q a)⁻¹) / n) := by
  have t := hasSum_sum (s := range n) (fun a _ => term_sum h e b a)
  refine (hasSum_subtype_iff_indicator (s := {c : Fin n → ℕ | n ∣ moment c})
    (f := fun c => q^(mass c))).mpr ?_
  apply (t.div_const (n:ℂ)).congr_fun
  intro c
  simp_rw [term_eq,← mul_sum,filter_sum e]
  have u : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  by_cases g : n ∣ moment c
  · simp [Set.indicator,g,u]
  simp [Set.indicator,g]

theorem molien (h : 0 < n) (e : IsPrimitiveRoot z n) (b : ‖q‖ < 1) :
    HasSum (series n q) ((∑ a ∈ range n,(bin n z q a)⁻¹) / n) := by
  have t := (coordinates h).hasSum_iff.mpr (vectors_sum h e b)
  apply t.congr_fun
  intro p
  rw [series,weight h p,Int.toNat_natCast]
  rfl

theorem nz_bin (h : 0 < n) (e : IsPrimitiveRoot z n) (b : ‖q‖ < 1) (a : ℕ) :
    bin n z q a ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_
  have v : ‖q * (z^a)^i‖ < 1 := by simpa [norm_mul,norm_pow,e.norm'_eq_one h.ne'] using b
  intro g
  rw [← g,norm_one] at v
  exact lt_irrefl _ v
end Leaf
