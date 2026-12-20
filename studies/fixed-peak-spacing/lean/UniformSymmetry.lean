import UniformVolume

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem pair_distinct_ae (i : Fin (n+1)) (j : Fin n) :
    ∀ᵐ x ∂cube (n+1), x (i.succAbove j) ≠ x i := by
  have h : ∀ᵐ v ∂unitLaw.prod (cube n), v.2 j ≠ v.1 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact Eventually.of_forall fun x => Measure.ae_eval_ne (fun _ => unitLaw) j x
    · exact (measurableSet_eq_fun ((measurable_pi_apply (X := fun _ => ℝ) j).comp measurable_snd)
        measurable_fst).compl
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) i
  exact mp.quasiMeasurePreserving.ae h

theorem injective_ae (n : ℕ) : ∀ᵐ x ∂cube n, Function.Injective x := by
  cases n with
  | zero => exact Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _
  | succ n =>
    have h : ∀ᵐ x ∂cube (n+1), ∀ i j, x (Fin.succAbove i j) ≠ x i :=
      eventually_all.mpr fun i => eventually_all.mpr (pair_distinct_ae i)
    filter_upwards [h] with x hx
    intro i j eq
    by_contra d
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq d
    exact hx j k eq

theorem below_ae (n : ℕ) : ∀ᵐ x ∂cube n, ∀ i, x i < 1 := by
  apply eventually_all.mpr
  intro i
  have le : ∀ᵐ t ∂unitLaw, t ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hd : ∀ᵐ x ∂cube n, x i ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ => unitLaw) (i := i)).eventually le
  filter_upwards [hd, Measure.ae_eval_ne (fun _ : Fin n => unitLaw) i 1] with x hx ne
  exact lt_of_le_of_ne hx.2 ne

def shuffle (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm

theorem shuffle_apply (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    shuffle σ x = x ∘ σ := by
  ext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ.symm x (σ i)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem shuffle_mp (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (shuffle σ) (cube n) (cube n) :=
  measurePreserving_piCongrLeft (fun _ => unitLaw) σ.symm

theorem sum_by_symmetry {F : (Fin n → ℝ) → ℝ} (h : Integrable F (cube n)) {b : ℝ}
    (hb : ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, x i < 1) →
      ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) = b) :
    b = (n.factorial : ℝ) * ∫ x, F x ∂cube n := by
  have eq : (fun _ => b) =ᵐ[cube n] fun x => ∑ σ : Equiv.Perm (Fin n), F (shuffle σ x) := by
    filter_upwards [injective_ae n,below_ae n] with x hx hu
    simp only [shuffle_apply]
    exact (hb x hx hu).symm
  have e := integral_congr_ae eq
  rw [integral_finsetSum (f := fun σ x => F (shuffle σ x)) _
    (fun σ _ => (shuffle_mp σ).integrable_comp_of_integrable h)] at e
  have row (σ : Equiv.Perm (Fin n)) :
      (∫ x, F (shuffle σ x) ∂cube n) = ∫ x, F x ∂cube n :=
    (shuffle_mp σ).integral_comp' F
  simpa [row,Fintype.card_perm] using e

end
end Peak
