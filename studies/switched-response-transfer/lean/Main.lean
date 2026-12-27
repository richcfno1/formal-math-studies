import Scalar
import SharpDelay

/-!
The principal statements in record coordinates. A failed test admits
every scalar at a single word, even with the probes and modes fixed.
-/

noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ X]
variable (D : Record A P Q)

def order := portCost D - pivot D

theorem least_dimension :
    (∃ (Y : Submodule ℝ (outSpace D)) (M : Model A P Q (State D Y)),
      observe M = D ∧ finrank ℝ (State D Y) = order D) ∧
    ∀ (Z : Type) [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
      (L : Model A P Q Z), observe L = D → order D ≤ finrank ℝ Z := by
  obtain ⟨Y, M, hm, ht⟩ := attain D
  unfold tight at ht
  rw [hm] at ht
  unfold order
  refine ⟨⟨Y, M, hm, by omega⟩, ?_⟩
  intro Z _ _ _ L hl
  have hh := dimension_bound L
  rw [hl] at hh
  omega

omit [FiniteDimensional ℝ X] in
theorem order_iff (M : Model A P Q X) (hm : observe M = D) :
    finrank ℝ X = order D ↔ tight M := by
  obtain ⟨Y, L, hl, ht⟩ := attain D
  unfold tight at *
  rw [hl] at ht
  rw [hm, order]
  omega

theorem response_dichotomy (M : Model A P Q X) (hm : observe M = D)
    (ht : finrank ℝ X = order D) (n : ℕ) :
    (passes D n ∧ identified M n) ∨
    (¬ passes D n ∧ ∃ w : List A, w.length ≤ n ∧ freeWord M w) := by
  have h := (order_iff D M hm).mp ht
  rw [← hm]
  by_cases hp : passes (observe M) n
  · exact Or.inl ⟨hp, (identified_iff M h _).mpr hp⟩
  · exact Or.inr ⟨hp, obstruction _ (fun hh => hp ((decision M (tight_covered M h) _).mpr hh))⟩

theorem shorter_horizon (M : Model A P Q X) (hm : observe M = D)
    (ht : finrank ℝ X = order D) (hn : D.r ≠ 0 ∨ D.l ≠ 0) :
    (∀ n, identified M n) ↔ passes D (pivot D) := by
  have h := (order_iff D M hm).mp ht
  refine ⟨fun hh => ?_, fun hp => ?_⟩
  · rw [← hm]
    exact (identified_iff _ h _).mp (hh _)
  · rw [global_decision _ h, hm]
    by_contra hf
    obtain ⟨hr, hl, _⟩ := (last_step_iff D).mp ⟨hp, hf⟩
    exact hn.elim (fun h' => h' hr) (fun h' => h' hl)

omit [FiniteDimensional ℝ Q] in
theorem comparable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (M : Model A P Q X) (N : Model A P Q Y)
    (ht : tight M) (hu : tight N) (w : List A)
    (hm : passes (observe M) w.length) (hn : passes (observe N) w.length) :
    ∃ d, defects M N w d ∧ d.sum = answer M w - answer N w ∧
    ∀ ε : ℝ, (∀ t ∈ d, |t| ≤ ε) →
      |answer M w - answer N w| ≤ (2*(w.length : ℝ)+3)*ε := by
  obtain ⟨d, hd⟩ := has_defects M N w ((decision M (tight_covered _ ht) _).mp hm).1
    ((decision N (tight_covered _ hu) _).mp hn).2
  exact ⟨d, hd, (transfer M N hd).2, stability M N hd⟩

end Response
