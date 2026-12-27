import Support

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {p : ℝ} {s : Search V}

theorem game_value (hp : Interior V p) :
    Guarantees (uniform V) p (value V p) ∧
    ∀ s : Search V, ∀ v : ℝ, Guarantees s p v → v ≤ value V p := by
  refine ⟨sufficient uniform_prob hp.positive.le uniform_balanced, fun s v h => ?_⟩
  have c : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 0 < Fintype.card V by have := hp.size; omega)
  have g := sum_le_sum (s := univ) (fun i _ => h.2 i _ (base_attack hp i))
  rw [base_sum h.1 hp, sum_const, card_univ, nsmul_eq_mul] at g
  exact le_of_mul_le_mul_left g c

theorem searcher_iff (hp : Interior V p) :
    Guarantees s p (value V p) ↔ Prob s ∧ Balanced s :=
  ⟨fun h => ⟨h.1, necessary hp h⟩, fun h => sufficient h.1 hp.positive.le h.2⟩

def bias (s : Search V) (i j : V) : ℝ := s (earlier i j) - off i j / 2

theorem bias_necessary (hp : Interior V p) (hg : Guarantees s p (value V p)) :
    Circulation (bias s) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold bias
    rw [off_symm j i]
    linarith [compare_two hg.1 i j]
  simp only [bias, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, off_sum]
  have a := (necessary hp hg).1 i
  unfold rank at a
  linarith

theorem bias_sufficient (hp : Interior V p) {D : V → V → ℝ} (hd : Circulation D)
    {t : ℝ} (ht : |t| * budget D ≤ 2 * (total V)⁻¹) :
    Guarantees (perturb D t) p (value V p) ∧ bias (perturb D t) = fun i j => t * D i j := by
  refine ⟨(searcher_iff hp).mpr ⟨perturb_prob D ht, perturb_balanced hd t⟩, ?_⟩
  funext i j
  simp [bias, realization hd]

theorem directions (hp : Interior V p) (D : V → V → ℝ) :
    Circulation D ↔ ∃ t : ℝ, 0 < t ∧ ∃ s : Search V, Guarantees s p (value V p) ∧
      bias s = fun i j => t * D i j := by
  constructor
  · intro hd
    have a : 0 ≤ budget D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have b : 0 < 2 * (total V)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr total_pos)
    let t := 2 * (total V)⁻¹ / (budget D + 1)
    have ht : 0 < t := div_pos b (by linarith)
    refine ⟨t, ht, perturb D t, bias_sufficient hp hd ?_⟩
    rw [abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (show budget D ≤ budget D + 1 by linarith) ht.le).trans
      (div_mul_cancel₀ _ (show budget D + 1 ≠ 0 by linarith)).le
  rintro ⟨t,ht,s,hg,he⟩
  have a := bias_necessary hp hg
  rw [he] at a
  constructor
  · intro i j
    apply mul_left_cancel₀ ht.ne'
    rw [mul_neg]
    exact a.1 i j
  intro i
  have w := a.2 i
  rw [← mul_sum] at w
  exact (mul_eq_zero.mp w).resolve_left ht.ne'

theorem hider_iff {z : Table V} (h : Admissible z p) (hp : Interior V p) :
    (∀ r, average z r ≤ value V p) ↔
      Small z ∧ Anonymous z ∧ ∀ i, ∑ A, z i A = 1 / Fintype.card V := by
  have a := adversary_iff (admissible_budget h)
  exact ⟨fun g => ⟨(a.mp g).1, (a.mp g).2, forced_uniform h hp.positive g⟩,
    fun g => a.mpr ⟨g.1, g.2.1⟩⟩

end Rescue
