import RangeRigidity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-! Continuity of the inverse moment map by compactness and rigidity.
The mass normalization keeps the auxiliary range compact even for
unbounded parameter spaces. No separation between different rules is needed. -/

namespace Prony
open Finset
variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a y b : Fin n → ℝ}

theorem mass_bound (h : Rule L U m x a) (i : Fin n) : a i ≤ m 0 := by
  rw [h.exactness 0 (by have := i.isLt; omega)]
  simp only [pow_zero, mul_one]
  exact single_le_sum (fun j _ => (h.mass j).le) (mem_univ i)

/-- Continuity of all observed moments implies continuity of each node
and each mass, once ordered nodes are unique. -/
theorem continuous_rule {S : Type*} [TopologicalSpace S]
    {M : S → ℕ → ℝ} {X A : S → Fin n → ℝ}
    (hn : 0 < n)
    (huniq : ∀ (m : ℕ → ℝ) (x a y b : Fin n → ℝ), Rule L U m x a → Rule L U m y b → x = y)
    (hm : ∀ k : ℕ, k < 2*n → Continuous (fun s => M s k))
    (h : ∀ s, Rule L U (M s) (X s) (A s)) :
    Continuous X ∧ Continuous A := by
  have hp (s : S) : 0 < M s 0 :=
    lt_of_lt_of_le ((h s).mass ⟨0, hn⟩) (mass_bound (h s) _)
  have hzero := hm 0 (by omega)
  let F (s : S) : (Fin n → Set.Icc L U) × (Fin n → Set.Icc (0:ℝ) 1) :=
    (fun i => ⟨X s i, ((h s).left i).le, ((h s).right i).le⟩,
     fun i => ⟨A s i / M s 0, (div_pos ((h s).mass i) (hp s)).le,
       (div_le_one (hp s)).mpr (mass_bound (h s) i)⟩)
  have hmass (s : S) (i : Fin n) : ((F s).2 i : ℝ) * M s 0 = A s i :=
    div_mul_cancel₀ _ (hp s).ne'
  have hgraph : Function.graph F =
      {q | (∀ i j : Fin n, i ≤ j → (q.2.1 i : ℝ) ≤ (q.2.1 j : ℝ)) ∧
           ∀ k : ℕ, k < 2*n → M q.1 k =
             ∑ i, (q.2.2 i : ℝ) * M q.1 0 * (q.2.1 i : ℝ) ^ k} := by
    ext ⟨s, d⟩
    rw [Function.mem_graph, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨fun _ _ hle => (h s).mono.monotone hle, ?_⟩
      intro k hk
      simp only [hmass]
      exact (h s).exactness k hk
    · rintro ⟨ho, he⟩
      let z (i : Fin n) := (d.1 i : ℝ)
      let w (i : Fin n) := (d.2 i : ℝ) * M s 0
      have hLU := lt_trans ((h s).left ⟨0, hn⟩) ((h s).right ⟨0, hn⟩)
      have g : Rule L U (M s) z w :=
        rule_of_weak hLU (rule_pd (h s)) (fun i j => ho i j) he
      have hz := huniq _ _ _ _ _ (h s) g
      have hw := masses_unique (h s) (show Rule L U (M s) (X s) w by rw [hz]; exact g)
      refine Prod.ext (funext fun i => Subtype.ext (congrFun hz i)) ?_
      funext i
      apply Subtype.ext
      exact mul_right_cancel₀ (hp s).ne' ((hmass s i).trans (congrFun hw i))
  have hf : Continuous F := by
    apply continuous_of_isClosed_graph
    rw [hgraph]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
    · refine isClosed_iInter fun k => isClosed_iInter fun hk => ?_
      exact isClosed_eq ((hm k hk).comp continuous_fst) (by fun_prop)
  refine ⟨continuous_pi fun i => ((continuous_apply i).comp hf.fst).subtypeVal, ?_⟩
  apply continuous_pi
  intro i
  simp_rw [← hmass]
  exact ((continuous_apply i).comp hf.snd).subtypeVal.mul hzero

/-- Every intermediate value of a continuous statistic occurs on the moment
segment. Different statistics need not attain their targets together. -/
theorem statistic_range (hx : Rule L U m x a) (hy : Rule L U p y b)
    (huniq : ∀ (m : ℕ → ℝ) (x a y b : Fin n → ℝ), Rule L U m x a → Rule L U m y b → x = y)
    (hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ u c : Fin n → ℝ,
      Rule L U (fun k => (1-t)*m k + t*p k) u c)
    (hn : 0 < n) (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hf : Continuous (Function.uncurry f)) {z : ℝ} (hxz : f x a ≤ z) (hzy : z ≤ f y b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ u c : Fin n → ℝ,
      Rule L U (fun k => (1-t)*m k + t*p k) u c ∧ f u c = z := by
  let M (t : Set.Icc (0:ℝ) 1) (k : ℕ) := (1 - (t:ℝ)) * m k + (t:ℝ) * p k
  have hfit (t : Set.Icc (0:ℝ) 1) : ∃ u c : Fin n → ℝ, Rule L U (M t) u c :=
    hseg t t.property
  choose X A h using hfit
  have hM (k : ℕ) (_ : k < 2*n) : Continuous (fun t => M t k) := by
    unfold M
    fun_prop
  obtain ⟨hX, hA⟩ := continuous_rule hn huniq hM h
  have hc : Continuous (fun t => f (X t) (A t)) := hf.comp (hX.prodMk hA)
  let t₀ : Set.Icc (0:ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0:ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h₀ : X t₀ = x := huniq _ _ _ _ _ (h t₀) (by simpa [M, t₀] using hx)
  have h₁ : X t₁ = y := huniq _ _ _ _ _ (h t₁) (by simpa [M, t₁] using hy)
  have ha₀ : A t₀ = a := masses_unique (h t₀) (by rw [h₀]; simpa [M, t₀] using hx)
  have ha₁ : A t₁ = b := masses_unique (h t₁) (by rw [h₁]; simpa [M, t₁] using hy)
  have hz : z ∈ Set.Icc (f (X t₀) (A t₀)) (f (X t₁) (A t₁)) := by
    rw [h₀, h₁, ha₀, ha₁]
    exact ⟨hxz, hzy⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ t₀ t₁ hc hz
  exact ⟨t, t.property, X t, A t, h t, ht⟩

end Prony
