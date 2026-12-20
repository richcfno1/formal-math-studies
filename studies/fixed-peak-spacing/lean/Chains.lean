import KBasic
open MeasureTheory
namespace Peak
noncomputable section

theorem swap {f : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) =
    ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, f x y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact IntegrableOn.mono_set
    (ContinuousOn.integrableOn_compact
      ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))) h.continuousOn)
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem K_comp {X : Type*} [TopologicalSpace X] (d : ℕ) {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun t => K d (x t) (y t) :=
  by unfold K; fun_prop

theorem chain_cont (a : List ℕ) : Continuous (fun p : ℝ × ℝ => chain a p.1 p.2) := by
  induction a with
  | nil => simpa only [chain] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (1:ℝ)))
  | cons d t ih =>
    cases t with
    | nil => simpa only [chain] using K_cont d
    | cons e t =>
      simp only [chain]
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
      exact (K_comp d (continuous_fst.fst) continuous_snd).mul
        (ih.comp (continuous_snd.prodMk (continuous_fst.snd)))

theorem chain_comp {X : Type*} [TopologicalSpace X] (a : List ℕ) {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun t => chain a (x t) (y t) :=
  (chain_cont a).comp (hx.prodMk hy)

theorem chain_cons {a : List ℕ} (d : ℕ) (ha : a ≠ []) (x y : ℝ) :
    chain (d::a) x y = ∫ z in (0:ℝ)..1, K d x z * chain a z y := by
  cases a with
  | nil => contradiction
  | cons => rw [chain]

theorem chain_append {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) (x y : ℝ) :
    chain (a++b) x y = ∫ z in (0:ℝ)..1, chain a x z * chain b z y := by
  induction a generalizing x with
  | nil => contradiction
  | cons d t ih =>
    rw [List.cons_append,chain_cons _ (by simp [hb])]
    by_cases ht : t=[]
    · subst t; simp [chain]
    simp_rw [ih ht,chain_cons d ht,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const,mul_assoc]
    apply swap
    exact (K_comp d continuous_const continuous_fst).mul
      ((chain_comp t continuous_fst continuous_snd).mul
        (chain_comp b continuous_snd continuous_const))

theorem chain_reverse (a : List ℕ) (x y : ℝ) : chain a.reverse x y = chain a y x := by
  induction a generalizing x y with
  | nil => simp [chain]
  | cons d t ih =>
    by_cases ht : t=[]
    · subst t; simp [chain,K_symm d x y]
    rw [List.reverse_cons,chain_append (by simp [ht]) (by simp),chain_cons d ht]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [ih,chain,K_symm d z y,mul_comm]

theorem chain_nonneg (a : List ℕ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0 ≤ chain a x y := by
  induction a generalizing x with
  | nil => simp [chain]
  | cons d t ih =>
    by_cases ht : t=[]
    · subst t; rw [chain]; exact K_nonneg d hx hy
    rw [chain_cons d ht]
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun z hz => mul_nonneg (K_nonneg d hx hz.1) (ih hz.1))

theorem chain_pos {a : List ℕ} (ha : ∀ d ∈ a, 2≤d) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    0 < chain a x y := by
  induction a generalizing x with
  | nil => simp [chain]
  | cons d t ih =>
    have hd := ha d (by simp)
    by_cases ht : t=[]
    · subst t; rw [chain]; exact K_pos hd hx hy
    rw [chain_cons d ht]
    exact intervalIntegral.integral_pos zero_lt_one
      ((K_comp d continuous_const continuous_id).mul
        (chain_comp t continuous_id continuous_const)).continuousOn
      (fun z hz => mul_nonneg (K_nonneg d hx.le hz.1.le) (chain_nonneg t hz.1.le hy.le))
      ⟨1,by simp,mul_pos (K_pos hd hx one_pos)
        (ih (fun e he => ha e (by simp [he])) one_pos)⟩

end
end Peak
