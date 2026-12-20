import Counting
import Rates
import Systems

/-! # A frequency cap above one half allows arbitrarily small proportional entropy loss -/

namespace Capped
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def frequency (F : Finset (Finset I)) (i : I) : ℝ :=
  ((F.filter fun x => i ∈ x).card : ℝ) / F.card

/-- All estimates hold on the same family for every integer s at least two. -/
theorem finite_example (s : ℕ) (hs : 2 ≤ s) :
    ∃ F : Rows (Fin (2*s)) (reps s), 1 < F.card ∧ Closed F ∧
      (∀ i, frequency F i ≤ ((s : ℝ)+2)/(2*s)) ∧
      (1-5/(↑(2*s : ℕ) : ℝ)) * Real.log F.card ≤ unionEntropy F := by
  let J := Fin (2*s)
  have he : Fintype.card J = 2*s := Fintype.card_fin _
  let F := layers J s (reps s)
  have hlo : 2*s*2^width s ≤ F.card := size_lower s he
  have hp : 1 < F.card := lt_of_lt_of_le (lt_of_lt_of_le (by omega : 1 < 2*s)
    (Nat.le_mul_of_pos_right _ (by positivity))) hlo
  refine ⟨F,hp,fun _ hx _ hy => layers_closed _ _ hx hy,?_,?_⟩
  · intro i
    have hc := degree_upper s he hs i
    have hm : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by omega)
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    rw [frequency,div_le_div_iff₀ hm (by positivity)]
    have H : ((F.filter fun x => i ∈ x).card) * (2*s) ≤ (s+2)*F.card := by
      calc
        _ ≤ ((s+2)*2^width s) * (2*s) := Nat.mul_le_mul_right _ hc
        _ = (s+2)*(2*s*2^width s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hlo
    exact_mod_cast H
  · exact rate (by omega : 4 ≤ 2*s) (width_lower s) (retained_ratio s hs)
      (size_upper s he hs) hp (entropy_estimate s he hs)

/-- The cap and the putative entropy factor are independently quantified.
The frequency bound is strict at every point. -/
theorem capped_counterexample {u v : ℝ} (hu : 1/2 < u) (hv : v < 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (F : Finset (Finset J)),
      1 < F.card ∧ Closed F ∧ (∀ i, frequency F i < u) ∧
      v * Real.log F.card < unionEntropy F := by
  obtain ⟨s,hs,ha,hb⟩ := choose_size hu hv
  obtain ⟨F,hF,hc,hp,hl⟩ := finite_example s hs
  exact ⟨_,_,_,F,hF,hc,fun i => (hp i).trans_lt ha,
    (mul_lt_mul_of_pos_right hb (Real.log_pos (by exact_mod_cast hF))).trans_le hl⟩

def UniformLoss (u : ℝ) : Prop :=
  ∃ v : ℝ, v < 1 ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (F : Finset (Finset J)),
    1 < F.card → Closed F → (∀ i, frequency F i ≤ u) →
    unionEntropy F ≤ v * Real.log F.card

theorem no_uniform_loss {u : ℝ} (hu : 1/2 < u) : ¬ UniformLoss u := by
  rintro ⟨v,hv,h⟩
  obtain ⟨J,hJ,dJ,F,hF,hc,hp,hl⟩ := capped_counterexample hu hv
  exact hl.not_ge (h J F hF hc (fun i => (hp i).le))

end Capped
