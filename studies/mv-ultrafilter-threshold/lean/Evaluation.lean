import Coalitions

/-! Ultrafilter evaluations on possibly infinite cubes. -/

noncomputable section
namespace MVRepair
open Set Filter Topology
variable {I : Type*} {x : Vote I}

def value (U : Ultrafilter I) : Rule I := fun x => (U : Filter I).limUnder x

theorem value_spec (U : Ultrafilter I) (hx : Good x) :
    value U x ∈ Icc (0:ℝ) 1 ∧ Tendsto x (U : Filter I) (𝓝 (value U x)) := by
  have hm : Icc (0:ℝ) 1 ∈ Ultrafilter.map x U := by
    rw [← Ultrafilter.mem_coe,Ultrafilter.coe_map,mem_map]
    exact mem_of_superset univ_mem fun i _ => hx i
  obtain ⟨t,ht,hu⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hu
  have hl : Tendsto x (U : Filter I) (𝓝 t) := hu
  rw [value,hl.limUnder_eq]
  exact ⟨ht,hl⟩

theorem eval_flip (U : Ultrafilter I) (hx : Good x) :
    value U (flipV x) = 1 - value U x :=
  (tendsto_const_nhds.sub (value_spec U hx).2).limUnder_eq

theorem eval_plus (U : Ultrafilter I) {y : Vote I} (hx : Good x) (hy : Good y) :
    value U (plusV x y) = min 1 (value U x + value U y) :=
  (tendsto_const_nhds.min ((value_spec U hx).2.add (value_spec U hy).2)).limUnder_eq

theorem eval_exact (U : Ultrafilter I) : Approx (value U) 0 := by
  refine ⟨le_rfl,tendsto_const_nhds.limUnder_eq,
    fun _ hx => (value_spec U hx).1,fun _ hx => eval_flip U hx,?_⟩
  intro x y hx hy
  simp [eval_plus U hx hy]

theorem eval_wins {U : Ultrafilter I} {A : Set I} (ha : A ∈ U) : value U (mark A) = 1 :=
  (tendsto_nhds_of_eventually_eq
    (eventually_of_mem (Ultrafilter.mem_coe.mpr ha)
      (fun i hi => show mark A i = 1 by simp [mark,hi]))).limUnder_eq

theorem eval_loses {U : Ultrafilter I} {A : Set I} (ha : A ∉ U) : value U (mark A) = 0 := by
  have he := eval_wins (Ultrafilter.compl_mem_iff_notMem.mpr ha)
  rw [complement (eval_exact U)] at he
  linarith

theorem eval_tracks (U : Ultrafilter I) : Tracks (value U) U := by
  intro A
  by_cases ha : A ∈ U
  · rw [eval_wins ha]
    exact iff_of_true ha (by norm_num)
  · rw [eval_loses ha]
    exact iff_of_false ha (by norm_num)

theorem eval_separation {U V : Ultrafilter I} (hne : U ≠ V) :
    ∃ x, Good x ∧ |value U x - value V x| = 1 := by
  have hs : ¬∀ A, A ∈ U ↔ A ∈ V := fun h => hne (Ultrafilter.ext h)
  obtain ⟨A,hA⟩ := not_forall.mp hs
  refine ⟨mark A,good_mark A,?_⟩
  by_cases hu : A ∈ U
  · have hv : A ∉ V := fun hv => hA (iff_of_true hu hv)
    norm_num [eval_wins hu,eval_loses hv]
  · have hv : A ∈ V := by by_contra hn; exact hA (iff_of_false hu hn)
    norm_num [eval_loses hu,eval_wins hv]

end MVRepair
