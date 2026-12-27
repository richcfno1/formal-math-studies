import Sensitivity

/-!
Exact attainment of the directional bound by two one-dimensional systems.
Their records have two-dimensional probe spaces and rank-one direct blocks.
-/

noncomputable section
open LinearMap Submodule Module

namespace Response

abbrev Pair := ℝ × ℝ
abbrev Wire := Model Unit Pair Pair ℝ

def leftWire (ε : ℝ) (n : ℕ) : Wire where
  J := LinearMap.fst ℝ _ _
  K := inl ℝ _ _
  T _ := LinearMap.id
  x := 1
  y := ((2 * (n : ℝ) + 2) * ε) • LinearMap.id

def rightWire (ε : ℝ) : Wire where
  J := LinearMap.snd ℝ _ _
  K := inr ℝ _ _
  T _ := LinearMap.id
  x := -ε
  y := LinearMap.id

def input (ε : ℝ) (j : ℕ) : Pair := (1, (2 * (j : ℝ) + 1) * ε)

def output (ε : ℝ) (j : ℕ) : Pair →ₗ[ℝ] ℝ :=
  (2 * (j : ℝ) * ε) • LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _

theorem wire_trace (ε : ℝ) (n j : ℕ) :
    Trace (leftWire ε n) (rightWire ε) (List.replicate j ())
      (input ε j) (output ε j) (List.replicate (2*j+2) ε) := by
  induction j with
  | zero =>
    have hd : directError (leftWire ε n) (rightWire ε) (input ε 0) (output ε 0) = ε := by
      simp [directError, observe, leftWire, rightWire, input, output]
    have hi : inError (leftWire ε n) (rightWire ε) (output ε 0) = ε := by
      simp [inError, observe, leftWire, rightWire, output]
    have h := Trace.start (M := leftWire ε n) (N := rightWire ε)
      (input ε 0) (output ε 0) rfl
    rw [hd, hi] at h
    exact h
  | succ j ih =>
    have h := Trace.step ih () (input ε (j+1)) (output ε (j+1)) rfl (by
      ext
      simp [output, rightWire])
    have hd : directError (leftWire ε n) (rightWire ε) (input ε (j+1)) (output ε (j+1)) =
        ε := by
      simp [directError, observe, leftWire, rightWire, input, output]
      ring
    have hs : shiftError (leftWire ε n) (rightWire ε) () (input ε j) (output ε (j+1)) =
        ε := by
      simp [shiftError, observe, leftWire, rightWire, input, output]
      ring
    rw [hd, hs] at h
    rw [List.replicate_succ, show 2*(j+1)+2 = (2*j+2+1)+1 by omega,
      List.replicate_succ, List.replicate_succ]
    exact h

theorem wire_defects (ε : ℝ) (n : ℕ) :
    defects (leftWire ε n) (rightWire ε) (List.replicate n ())
      (List.replicate (2*n+3) ε) := by
  refine ⟨_, _, _, wire_trace ε n n, ?_, ?_⟩
  · ext
    simp [output, rightWire]
  · have h : outError (leftWire ε n) (rightWire ε) (input ε n) = ε := by
      simp [outError, observe, leftWire, rightWire, input]
      ring
    rw [h]
    exact List.replicate_succ

theorem exact_error (ε : ℝ) (n : ℕ) :
    answer (leftWire ε n) (List.replicate n ()) - answer (rightWire ε) (List.replicate n ()) =
      (2 * (n : ℝ) + 3) * ε := by
  rw [← (transfer _ _ (wire_defects ε n)).2, List.sum_replicate, nsmul_eq_mul]
  push_cast
  rfl

variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

theorem full_probes (M : Model A P Q X)
    (hj : Function.Surjective M.J) (hk : Function.Injective M.K) :
    covered M ∧ ∀ n, certified M n := by
  have hv := ker_eq_bot.mpr hk
  have hu := range_eq_top.mpr hj
  refine ⟨by unfold covered; rw [hu]; exact le_top, fun n => ?_⟩
  refine ⟨by rw [hu]; exact le_top, (tower_le M _ n _).mpr ?_⟩
  intro w _ v hm
  rw [hv, mem_bot] at hm
  rw [hm, map_zero]
  exact zero_mem _

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ P]

theorem full_minimum (M : Model A P Q X)
    (hj : Function.Surjective M.J) (hk : Function.Injective M.K) :
    tight M ∧ ∀ n, identified M n := by
  obtain ⟨hc, h⟩ := full_probes M hj hk
  have ht : tight M := by
    refine (tight_iff M).mpr ⟨le_antisymm (input_bound _) ?_,
      le_antisymm ?_ (output_bound _), hc⟩
    · refine (show nullPorts (observe M) ≤ ker (observe M).H from
        inf_le_left.trans inf_le_left).trans ?_
      intro p hp
      exact mem_ker.mpr (hk (by rw [map_zero]; exact mem_ker.mp hp))
    · refine le_trans ?_ (show range (observe M).H ≤ outSpace (observe M) from
        le_sup_left.trans le_sup_left)
      change _ ≤ range (M.K ∘ₗ M.J)
      rw [range_comp, range_eq_top.mpr hj, Submodule.map_top]
  exact ⟨ht, fun n => (identified_iff _ ht _).mpr ((decision _ hc _).mpr (h n))⟩

theorem wire_minima (ε : ℝ) (n : ℕ) :
    (tight (leftWire ε n) ∧ ∀ j, identified (leftWire ε n) j) ∧
    (tight (rightWire ε) ∧ ∀ j, identified (rightWire ε) j) := by
  exact ⟨full_minimum _ (fun x => ⟨(x, 0), rfl⟩) (fun _ _ h => congrArg Prod.fst h),
    full_minimum _ (fun x => ⟨(0, x), rfl⟩) (fun _ _ h => congrArg Prod.snd h)⟩

end Response
