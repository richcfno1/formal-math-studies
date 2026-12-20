import Inversion

noncomputable section
namespace Leaf
open Polynomial Finset

variable {n : ℕ} {z q : ℂ}

theorem geometric (f : Fin n → ℂ) (g : ∀ i, ‖f i‖ < 1) :
    HasSum (fun c : Fin n → ℕ => ∏ i, f i ^ c i) (∏ i, (1 - f i)⁻¹) ∧
    Summable (fun c : Fin n → ℕ => ‖∏ i, f i ^ c i‖) := by
  induction n with
  | zero =>
    refine ⟨?_,(hasSum_fintype _).summable⟩
    convert hasSum_fintype (fun c : Fin 0 → ℕ => ∏ i, f i ^ c i) using 1
    simp
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i => f i.succ) (fun i => g _)
    let E := Fin.consEquiv (n := n) (fun _ => ℕ)
    have t : Summable (fun i : ℕ => ‖f 0 ^ i‖) := by
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (g _)
    have m := t.mul_norm b
    rw [Fin.prod_univ_succ,← E.hasSum_iff,← E.summable_iff]
    have u := (hasSum_geometric_of_norm_lt_one (g 0)).mul a m.of_norm
    constructor
    · apply u.congr_fun
      intro p
      simp [E,Fin.prod_univ_succ]
    apply m.congr
    intro p
    simp [E,Fin.prod_univ_succ]

theorem filter_sum (e : IsPrimitiveRoot z n) (m : ℕ) :
    (∑ a ∈ range n, (z ^ m)^a) = if n ∣ m then (n:ℂ) else 0 := by
  split
  · rename_i d
    simp [(e.pow_eq_one_iff_dvd _).mpr d]
  · rename_i d
    rw [geom_sum_eq (mt (e.pow_eq_one_iff_dvd m).mp d),← pow_mul,mul_comm m,
      pow_mul,e.pow_eq_one,one_pow,sub_self,zero_div]

def bin (n : ℕ) (z q : ℂ) (a : ℕ) :=
  ∏ i ∈ range n, (1 - q * (z^a)^i)

def term (n : ℕ) (z q : ℂ) (a : ℕ) (c : Fin n → ℕ) :=
  ∏ i, (q * (z^a)^i.val) ^ c i

theorem term_sum (h : 0 < n) (e : IsPrimitiveRoot z n) (b : ‖q‖ < 1) (a : ℕ) :
    HasSum (term n z q a) (bin n z q a)⁻¹ := by
  have u : ∀ i : Fin n, ‖q * (z^a)^i.val‖ < 1 := by
    intro i
    simpa [norm_mul,norm_pow,e.norm'_eq_one h.ne'] using b
  rw [bin,← Fin.prod_univ_eq_prod_range,← prod_inv_distrib]
  exact (geometric _ u).1

theorem term_eq (a : ℕ) (c : Fin n → ℕ) :
    term n z q a c = q^(mass c) * (z^(moment c))^a := by
  unfold term mass moment
  simp_rw [mul_pow,prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
  rw [mul_comm (∑ i, i.val * c i),mul_sum]
  simp_rw [mul_assoc]
end Leaf
