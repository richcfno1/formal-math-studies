import UniformVolume
import Chains
import ValleyPower

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

def blend (A : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in (0:ℝ)..1, A x y * f y

variable {f : ℝ → ℝ} {a b x : ℝ}

theorem box_integrable {g : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry g)) (a b : ℝ) :
    Integrable (Function.uncurry g)
      ((volume.restrict (Set.Ioc a b)).prod unitLaw) := by
  rw [unitLaw,Measure.prod_restrict]
  exact IntegrableOn.mono_set
    (ContinuousOn.integrableOn_compact
      ((isCompact_Icc (a:=a) (b:=b)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))) h.continuousOn)
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem rising_box (n : ℕ) (hf : Continuous f) (a b : ℝ) :
    Integrable (Function.uncurry (fun z y => rising n z y * f y))
      ((volume.restrict (Set.Ioc a b)).prod unitLaw) := by
  have he : Function.uncurry (fun z y => rising n z y * f y) =
      {p : ℝ × ℝ | p.1 < p.2}.indicator
        (Function.uncurry (fun z y => (y-z)^n/(n.factorial:ℝ) * f y)) := by
    ext p
    simp only [Function.uncurry,rising,Set.indicator,Set.mem_ofPred_eq]
    split <;> simp
  rw [he]
  apply Integrable.indicator _ (measurableSet_lt measurable_fst measurable_snd)
  apply box_integrable
  unfold Function.uncurry
  fun_prop

theorem kernel_mix (n : ℕ) (hf : Continuous f) (hx : 0 ≤ x) :
    (∫ z in (0:ℝ)..x, blend (K (n+1)) f z + blend (rising n) f z) =
      blend (K (n+2)) f x := by
  let M := (volume.restrict (Set.Ioc (0:ℝ) x)).prod unitLaw
  have hk : Integrable (Function.uncurry (fun z y => K (n+1) z y * f y)) M :=
    box_integrable (g := fun z y => K (n+1) z y * f y) ((K_comp (n+1) continuous_fst continuous_snd).mul
      (hf.comp continuous_snd)) _ _
  have hr := rising_box n hf 0 x
  have hs : Integrable (Function.uncurry (fun z y =>
      K (n+1) z y * f y + rising n z y * f y)) M := hk.add hr
  have he (z : ℝ) :
      blend (K (n+1)) f z + blend (rising n) f z =
      ∫ y in (0:ℝ)..1, K (n+1) z y * f y + rising n z y * f y := by
    unfold blend
    apply Eq.symm
    apply intervalIntegral.integral_add
    · apply Continuous.intervalIntegrable
      exact (K_comp _ continuous_const continuous_id).mul hf
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hm : (fun y => rising n z y * f y) = (Set.Ioi z).indicator
          (fun y => (y-z)^n/(n.factorial:ℝ) * f y) := by
        ext y
        simp only [rising,Set.indicator,Set.mem_Ioi]
        split <;> simp
      rw [hm]
      apply IntegrableOn.indicator _ measurableSet_Ioi
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  simp only [he]
  simp only [blend,intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le zero_le_one]
  have hswap := integral_integral_swap hs
  unfold unitLaw at hswap
  rw [hswap]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp only [← add_mul,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_mul_const,kernel_rec n hx hy.1.le]

theorem rising_mix (n : ℕ) (hf : Continuous f) (hx : x ≤ 1) :
    (∫ z in x..1, blend (rising n) f z) = blend (rising (n+1)) f x := by
  simp only [blend,intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le zero_le_one]
  have hswap := integral_integral_swap (rising_box n hf x 1)
  unfold unitLaw at hswap
  rw [hswap]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp only [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_mul_const,
    rising_right n hx hy.2]

end
end Peak
