import Radius
import BypassTight
import Domain
import KemenyRatio

/-! Exact envelopes and recovery in the strict majority regime. -/
namespace Kemeny
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f : V → V} {x : ℝ} {n : ℕ}

theorem tight_iff (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) (hne : Fintype.card V ≠ 3) :
    Tight P ↔ ∃ f i q, Tour f ∧ 0 ≤ q ∧ q < 1 ∧ P = bypass f i q := by
  constructor
  · intro ht
    rcases (excess_nonneg hp hd).eq_or_lt with he | hpos
    · apply (worst_iff hp hd hx hn).mp
      intro f _
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      refine ⟨i, ?_⟩
      rw [← he, radius, mul_zero, zero_div]
      exact sub_nonneg.mpr (entry_le hp _ _)
    obtain ⟨f,hf⟩ := supported_nonempty hp hd hx
    obtain ⟨i,hi⟩ := tight_form_unique hp hd hx hpos ht hn hf
      (fun _ hg => tight_unique hp hd hx hpos ht hne hg hf)
    exact ⟨f,i,_,(mem_supported.mp hf).1,sub_nonneg.mpr (entry_le hp _ _),
      sub_lt_self _ (step_pos hp hf _), hi⟩
  · rintro ⟨f,i,q,hf,hq,h1,rfl⟩
    exact bypass_tight hf i hn hq h1

theorem bypass_irreducible (hf : Tour f) (i : V) {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) :
    Irreducible (bypass f i q) := by
  apply tour_irreducible hf
  intro k
  unfold bypass
  rw [ite_eq_left rfl]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h1) (by split <;> first | exact le_rfl | exact hq)

theorem inverse_profile (hn : 2 ≤ n) (hx0 : 0 ≤ x) (hx : x < 1) :
    (n - 1 : ℝ) * radius n x / (n - radius n x) = x := by
  have hc : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 + x := by linarith
  have hq := (radius_range hn hx0 hx).2
  rw [div_eq_iff (by linarith : (n : ℝ) - radius n x ≠ 0), radius]
  field_simp
  ring

/-- A witness at every prescribed excess, on exactly the prescribed number of states. -/
theorem sharp_profile (n : ℕ) (hn : 2 ≤ n) (hx0 : 0 ≤ x) (hx : x < 1) :
    ∃ P : Fin n → Fin n → ℝ, Law P ∧ Irreducible P ∧
      2 * constant P - (n - 1 : ℝ) = x ∧
      (∀ f, Tour f → ∃ i, radius n x ≤ 1 - P i (f i)) ∧
      (∀ f ∈ supported P, n * x ≤ odds P f * price n x) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f,hf⟩ := fin_tour n
  obtain ⟨hq,h1⟩ := radius_range hn hx0 hx
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa
  have hp := bypass_law f 0 hq h1.le
  have he : excess (bypass f 0 (radius n x)) = x := by
    rw [bypass_excess hf 0 hcard h1.le, Fintype.card_fin, inverse_profile hn hx0 hx]
  refine ⟨_, hp, bypass_irreducible hf 0 hq h1, ?_,
    fun _ hg => bypass_error hf 0 hcard h1.le hg, ?_⟩
  · simpa [excess_eq hp] using he
  · intro g hg
    simpa only [Fintype.card_fin, he] using bypass_tight hf 0 hcard hq h1 g hg

/-- Below this threshold the unique strict row maxima already determine a tour. -/
theorem majority_tour (hp : Law P) (hd : 0 < oneMass P) (hn : 2 ≤ Fintype.card V)
    (hx : (2 * (Fintype.card V : ℝ) - 1) * excess P < Fintype.card V - 1) :
    ∃! f, Tour f ∧ ∀ i, 1 / 2 < P i (f i) := by
  have hc : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hx0 := excess_nonneg hp hd
  have hx1 : excess P < 1 := by
    by_contra! h
    nlinarith
  obtain ⟨f, hf, _, h⟩ := simultaneous hp hd hx1 hn
  have hhalf : radius (Fintype.card V) (excess P) < 1 / 2 := by
    rw [radius, div_lt_iff₀ (by linarith : (0 : ℝ) < Fintype.card V - 1 + excess P)]
    linarith
  have hm (i : V) : 1 / 2 < P i (f i) := by linarith [h i]
  refine ⟨f, ⟨(mem_supported.mp hf).1,hm⟩, ?_⟩
  intro g hg
  funext i
  by_contra hne
  have he := single_le_sum (f := P i) (s := univ.erase (f i))
    (fun k _ => hp.1 i k) (mem_erase.mpr ⟨hne, mem_univ _⟩)
  rw [sum_erase_eq_sub (mem_univ _), hp.2] at he
  linarith [hm i, hg.2 i]

theorem majority_boundary (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) :
    let P := bypass f i (1 / 2)
    Law P ∧ Irreducible P ∧
      (2 * (Fintype.card V : ℝ) - 1) * excess P = Fintype.card V - 1 ∧
      ∀ j, P i j ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  refine ⟨bypass_law _ _ h0 h1.le, bypass_irreducible hf i h0 h1, ?_, ?_⟩
  · have hc : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    rw [bypass_excess hf i hn h1.le]
    have hd : (0 : ℝ) < Fintype.card V - 1 / 2 := by linarith
    rw [← mul_div_assoc, div_eq_iff hd.ne']
    ring
  · intro j
    by_cases hj : f i = j
    · subst j; norm_num [bypass, bypass_ne hf i hn]
    · simp only [bypass, ite_eq_right hj, change_self, zero_add]
      split <;> norm_num

end
end Kemeny
