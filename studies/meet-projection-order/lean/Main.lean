import Base
import Differences
import Smooth
import Holley
import Transport

/-! # Projected stochastic comparisons for cross intersections -/

namespace MeetProjection
open Finset

variable {ι : Type} [DecidableEq ι]

/-- A sufficient choice independent of the partner. -/
theorem of_free_additions (D F : Finset (Finset ι)) (A : Finset ι)
    (ha : ∀ i ∉ A, ∀ x ∈ F, insert i x ∈ F) : Hits D F A := by
  have aux : ∀ s : Finset ι, (∀ i ∈ s, i ∉ A) → ∀ x ∈ F, s ∪ x ∈ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ x hx; simpa only [empty_union] using hx
    | @insert i s _ ih =>
      intro hs x hx
      rw [insert_union]
      exact ha i (hs i (mem_insert_self i s)) _
        (ih (fun j hj => hs j (mem_insert_of_mem hj)) x hx)
  apply (admissible_iff_hits D F A).mp
  intro z _ x hx hsub
  have he : z ∪ x = (z \ A) ∪ x := by
    ext i
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hi | hi)
      · by_cases ha' : i ∈ A
        · exact Or.inr (mem_inter.mp (hsub (mem_inter.mpr ⟨hi, ha'⟩))).1
        · exact Or.inl ⟨hi, ha'⟩
      · exact Or.inr hi
    · exact fun h => h.imp And.left id
  rw [he]
  exact aux _ (fun _ hi => (mem_sdiff.mp hi).2) x hx

theorem flat_nonneg (F : Finset (Finset ι)) {c : ℝ} (hc : 0 ≤ c) (x : Finset ι) :
    0 ≤ flat F c x := by
  unfold flat
  split
  · exact hc
  · exact le_rfl

theorem slice_nonneg {r : Finset ι → ℝ} (hr : ∀ x, 0 ≤ r x)
    (A a x : Finset ι) : 0 ≤ slice (· ∩ A) r a x := by
  unfold slice
  split
  · exact hr x
  · exact le_rfl

/-- In comparable fibers the meet stays in the lower fiber and the join
stays in the upper fiber. Missing rows contribute zero. -/
theorem slice_cross {D F : Finset (Finset ι)} {A : Finset ι}
    (hs : Stable D F) (ha : Admissible D F A)
    {r : Finset ι → ℝ} (hr : ∀ z, 0 ≤ r z) (hf : FallsOn D r)
    {c : ℝ} (hc : 0 ≤ c) {a b : Finset ι} (hab : a ≤ b) (z x : Finset ι) :
    slice (· ∩ A) r a z * slice (· ∩ A) (flat F c) b x ≤
    slice (· ∩ A) r a (z ∩ x) * slice (· ∩ A) (flat F c) b (z ∪ x) := by
  have hzero := mul_nonneg (slice_nonneg hr A a (z ∩ x))
    (slice_nonneg (flat_nonneg F hc) A b (z ∪ x))
  by_cases hz : z ∈ D
  · by_cases hx : x ∈ F
    · by_cases hza : z ∩ A = a
      · by_cases hxb : x ∩ A = b
        · have hsub : z ∩ A ⊆ x ∩ A := by rw [hza, hxb]; exact hab
          have hmeet : (z ∩ x) ∩ A = a := by
            rw [← hza]
            ext i
            simp only [mem_inter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
              ⟨⟨h.1, (mem_inter.mp (hsub (mem_inter.mpr h))).1⟩, h.2⟩⟩
          have hjoin : (z ∪ x) ∩ A = b := by
            rw [← hxb]
            ext i
            simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hi | hi, hia⟩
              · exact mem_inter.mp (hsub (mem_inter.mpr ⟨hi, hia⟩))
              · exact ⟨hi, hia⟩
            · exact fun h => ⟨Or.inr h.1, h.2⟩
          simp only [slice, flat, hza, hxb, hmeet, hjoin, hx, ha _ hz _ hx hsub, ite_true]
          exact mul_le_mul_of_nonneg_right
            (hf.2 z hz _ (hs _ hz _ hx) inter_subset_left) hc
        · rw [show slice (· ∩ A) (flat F c) b x = 0 by simp [slice, hxb], mul_zero]
          exact hzero
      · rw [show slice (· ∩ A) r a z = 0 by simp [slice, hza], zero_mul]
        exact hzero
    · rw [show slice (· ∩ A) (flat F c) b x = 0 by simp [slice, flat, hx], mul_zero]
      exact hzero
  · rw [show slice (· ∩ A) r a z = 0 by simp [slice, hf.1 z hz], zero_mul]
    exact hzero

variable [Fintype ι]

/-- The output need only be antitone on its actual support family. -/
theorem projected_iff {D F : Finset (Finset ι)} {A : Finset ι}
    (hs : Stable D F) (ha : Hits D F A)
    {r : Finset ι → ℝ} (hr : ∀ z, 0 ≤ r z) (hf : FallsOn D r)
    {c : ℝ} (hc : 0 ≤ c) :
    Below r (flat F c) ↔ BelowOn A r (flat F c) := by
  refine ⟨restrict_test A, ?_⟩
  intro h f hfn hfm
  apply lift_test (fun x => x ∩ A) r (flat F c) f hr (flat_nonneg F hc) hfn h
  intro a b hab
  exact holley_test _ _ f (slice_nonneg hr A a) (slice_nonneg (flat_nonneg F hc) A b)
    hfn hfm (slice_cross hs ((admissible_iff_hits _ _ _).mpr ha) hr hf hc hab)

/-- Each side of the product can use a different set of marked coordinates. -/
theorem meet_projected_iff {F G : Finset (Finset ι)} {A B : Finset ι}
    (hF : Stable F F) (hG : Stable G G)
    (ha : Hits (meetFamily F G) F A) (hb : Hits (meetFamily F G) G B)
    {r : Finset ι → ℝ} (hr : ∀ z, 0 ≤ r z) (hf : FallsOn (meetFamily F G) r)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Below r (flat F c) ∧ Below r (flat G d) ↔
    BelowOn A r (flat F c) ∧ BelowOn B r (flat G d) := by
  have hs : Stable (meetFamily F G) G := by
    rw [meetFamily_comm]
    exact stable_meetFamily G F hG
  exact and_congr (projected_iff (stable_meetFamily F G hF) ha hr hf hc)
    (projected_iff hs hb hr hf hd)

/-- The three-point example reduces to one coordinate per input. -/
theorem example_hits :
    let F : Finset (Finset (Fin 3)) := {{1}, {1, 2}, {0, 1, 2}}
    let G : Finset (Finset (Fin 3)) := {{0}, {0, 2}, {0, 1, 2}}
    Stable F F ∧ Stable G G ∧ Hits (meetFamily F G) F {0} ∧
      Hits (meetFamily F G) G {1} ∧ ¬ Hits (meetFamily F G) F ∅ ∧
      ¬ Hits (meetFamily F G) G ∅ := by
  dsimp only
  unfold Stable Hits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- A probability law supported on D. -/
def Law (D : Finset (Finset ι)) (r : Finset ι → ℝ) : Prop :=
  (∀ z, 0 ≤ r z) ∧ (∀ z ∉ D, r z = 0) ∧ (∑ z, r z) = 1

/-- Optimality includes feasibility. -/
def Best (D : Finset (Finset ι)) (C : (Finset ι → ℝ) → Prop) (r : Finset ι → ℝ) : Prop :=
  Law D r ∧ C r ∧ ∀ s, Law D s → C s → entropy s ≤ entropy r

/-- A projected test inequality is inherited under a downward change of law. -/
theorem below_trans_on {s r p : Finset ι → ℝ} {A : Finset ι}
    (h : Below s r) (h' : BelowOn A r p) : BelowOn A s p :=
  fun f hf hm => (restrict_test A h f hf hm).trans (h' f hf hm)

/-- Every entropy maximizer for the projected problem solves the full problem,
including for competitors that are not antitone. -/
theorem meet_entropy {F G : Finset (Finset ι)} {A B : Finset ι}
    (hF : Stable F F) (hG : Stable G G)
    (ha : Hits (meetFamily F G) F A) (hb : Hits (meetFamily F G) G B)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {r : Finset ι → ℝ}
    (h : Best (meetFamily F G)
      (fun s => BelowOn A s (flat F c) ∧ BelowOn B s (flat G d)) r) :
    Best (meetFamily F G) (fun s => Below s (flat F c) ∧ Below s (flat G d)) r := by
  obtain ⟨hl, hproj, hopt⟩ := h
  have hfall : FallsOn (meetFamily F G) r := by
    apply optimum_falls _ _ hl.1 hl.2.1
    intro s hs hs' hmass hsr
    exact hopt s ⟨hs, hs', hmass.trans hl.2.2⟩
      ⟨below_trans_on hsr hproj.1, below_trans_on hsr hproj.2⟩
  exact ⟨hl, (meet_projected_iff hF hG ha hb hl.1 hfall hc hd).mpr hproj,
    fun s hs hf => hopt s hs ⟨restrict_test A hf.1, restrict_test B hf.2⟩⟩

/-- The feasible set of the projected optimization is compact, even with
an arbitrary number of increasing tests. -/
theorem compact_projected (D : Finset (Finset ι)) (A B : Finset ι) (p q : Finset ι → ℝ) :
    IsCompact {r | Law D r ∧ BelowOn A r p ∧ BelowOn B r q} := by
  have htest (T : Finset ι) (v : Finset ι → ℝ) :
      IsClosed {r | BelowOn T r v} := by
    unfold BelowOn
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro f
    by_cases h : (∀ x, 0 ≤ f x) ∧ Monotone f
    · simp only [h.1, h.2, forall_const]
      exact isClosed_le (continuous_finsetSum (f := fun x (r : Finset ι → ℝ) => r x * f (x ∩ T)) univ
        fun x _ => (continuous_apply x).mul continuous_const) continuous_const
    · simp only [← and_imp, h, false_implies, Set.ofPred_true]
      exact isClosed_univ
  have hlaw : IsClosed {r | Law D r} := by
    unfold Law
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_apply x)) (IsClosed.inter (isClosed_iInter ?_)
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const))
    intro z
    by_cases hz : z ∈ D
    · simp [hz]
    · simp only [hz, not_false_eq_true, true_implies]
      exact isClosed_eq (continuous_apply z) continuous_const
  apply (isCompact_Icc (a := (0 : Finset ι → ℝ)) (b := fun _ => 1)).of_isClosed_subset
  · exact hlaw.inter ((htest A p).inter (htest B q))
  intro r h
  refine ⟨h.1.1, fun z => ?_⟩
  exact (Finset.single_le_sum (s := univ) (f := r) (fun x _ => h.1.1 x)
    (mem_univ z)).trans h.1.2.2.le

/-- Starting with any projected feasible distribution, obtain a full feasible
one whose entropy is at least as large. No antitonicity assumption on the
starting distribution or prior existence of a maximizer is needed. -/
theorem meet_replacement {F G : Finset (Finset ι)} {A B : Finset ι}
    (hF : Stable F F) (hG : Stable G G)
    (ha : Hits (meetFamily F G) F A) (hb : Hits (meetFamily F G) G B)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {r : Finset ι → ℝ}
    (hl : Law (meetFamily F G) r)
    (hr : BelowOn A r (flat F c) ∧ BelowOn B r (flat G d)) :
    ∃ s, Best (meetFamily F G) (fun t => Below t (flat F c) ∧ Below t (flat G d)) s ∧
      entropy r ≤ entropy s := by
  have hcont : Continuous (entropy (ι := ι)) :=
    continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_apply x)
  obtain ⟨s, hs, hmax⟩ :=
    (compact_projected (meetFamily F G) A B (flat F c) (flat G d)).exists_isMaxOn
      ⟨r, hl, hr⟩ hcont.continuousOn
  refine ⟨s, meet_entropy hF hG ha hb hc hd ⟨hs.1, hs.2, ?_⟩, hmax ⟨hl, hr⟩⟩
  exact fun t ht hu => hmax ⟨ht, hu⟩

end MeetProjection
