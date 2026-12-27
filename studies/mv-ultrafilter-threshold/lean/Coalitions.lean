import Laws

/-! The Boolean obstruction is a losing partition into three cells. -/

noncomputable section
namespace MVRepair
open Set Filter

variable {I : Type*} {f : Rule I} {e d : ℝ}

def Tracks (f : Rule I) (U : Ultrafilter I) : Prop :=
  ∀ A, A ∈ U ↔ 1/2 < f (mark A)

def Triple (f : Rule I) (e : ℝ) : Prop :=
  ∃ A B C : Set I, A ∪ B ∪ C = univ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    f (mark A) ≤ e ∧ f (mark B) ≤ e ∧ f (mark C) ≤ e

theorem track_unique {U V : Ultrafilter I} (hu : Tracks f U) (hv : Tracks f V) :
    U = V := Ultrafilter.ext (fun A => (hu A).trans (hv A).symm)

theorem subset_loss (h : Approx f d) (hs : Split f e) (he : e+d < 1) {A B : Set I}
    (ha : f (mark A) ≤ e) (hab : B ⊆ A) : f (mark B) ≤ e := by
  have hc := absorbed h (good_mark B) (by linarith : f (mark A)+d < 1)
    (fun i hi => by simp [mark,show i ∉ B from fun hb => hi (hab hb)])
  rcases hs B with hl|hl
  · exact hl
  linarith

theorem union_loss (h : Approx f d) (hs : Split f e) (he : e+d < 1)
    (hn : ¬Triple f e) {A B : Set I} (ha : f (mark A) ≤ e)
    (hb : f (mark B) ≤ e) : f (mark (A ∪ B)) ≤ e := by
  rcases hs (A ∪ B) with hl|hl
  · exact hl
  exfalso
  refine hn ⟨A,B \ A,(A ∪ B)ᶜ,?_,?_,?_,?_,ha,
    subset_loss h hs he hb sdiff_subset,?_⟩
  · ext i
    simp only [mem_union,Set.mem_sdiff,mem_compl_iff,mem_univ,iff_true]
    tauto
  · exact Set.disjoint_left.mpr fun _ x y => y.2 x
  · exact Set.disjoint_left.mpr fun _ x y => y (Or.inl x)
  · exact Set.disjoint_left.mpr fun _ x y => y (Or.inr x.1)
  rw [complement h]
  linarith

theorem extract (h : Approx f d) (hs : Split f e) (he : e+d < 1) (hr : e < 1/2)
    (hn : ¬Triple f e) : ∃ U, Tracks f U := by
  let L : Filter I := {
    sets := {A | 1/2 < f (mark A)}
    univ_sets := by change 1/2 < f (mark univ); rw [mark_one h]; norm_num
    sets_of_superset := by
      intro A B ha hab
      change 1/2 < f (mark A) at ha
      change 1/2 < f (mark B)
      have hl : f (mark Aᶜ) ≤ e := by
        rw [complement h]
        rcases hs A with hk|hk <;> linarith
      have hk := subset_loss h hs he hl (compl_subset_compl.mpr hab)
      rw [complement h] at hk
      linarith
    inter_sets := by
      intro A B ha hb
      change 1/2 < f (mark A) at ha
      change 1/2 < f (mark B) at hb
      change 1/2 < f (mark (A ∩ B))
      have hl : f (mark Aᶜ) ≤ e := by
        rw [complement h]
        rcases hs A with hk|hk <;> linarith
      have hm : f (mark Bᶜ) ≤ e := by
        rw [complement h]
        rcases hs B with hk|hk <;> linarith
      have hk := union_loss h hs he hn hl hm
      rw [← compl_inter,complement h] at hk
      linarith }
  have : L.NeBot := by
    refine ⟨fun heq => ?_⟩
    have hz : (∅ : Set I) ∈ L := by rw [heq]; simp
    change 1/2 < f (mark ∅) at hz
    rw [mark_zero h] at hz
    norm_num at hz
  refine ⟨Ultrafilter.of L,fun A => ⟨?_,fun hx => Ultrafilter.of_le L hx⟩⟩
  intro ha
  by_contra! hw
  have hc : Aᶜ ∈ Ultrafilter.of L := by
    apply Ultrafilter.of_le L
    change 1/2 < f (mark Aᶜ)
    rw [complement h]
    rcases hs A with hk|hk <;> linarith
  exact (Ultrafilter.compl_mem_iff_notMem.mp hc) ha

theorem obstruction (hr : e < 1/2) (ht : Triple f e) {U : Ultrafilter I}
    (hu : Tracks f U) : False := by
  obtain ⟨A,B,C,he,_,_,_,ha,hb,hc⟩ := ht
  have hA : Aᶜ ∈ (U : Filter I) := Ultrafilter.compl_mem_iff_notMem.mpr
    (fun hm => by linarith [(hu A).mp hm])
  have hB : Bᶜ ∈ (U : Filter I) := Ultrafilter.compl_mem_iff_notMem.mpr
    (fun hm => by linarith [(hu B).mp hm])
  have hC : Cᶜ ∈ (U : Filter I) := Ultrafilter.compl_mem_iff_notMem.mpr
    (fun hm => by linarith [(hu C).mp hm])
  have hf := inter_mem (inter_mem hA hB) hC
  rw [← compl_union,← compl_union,he,compl_univ] at hf
  exact empty_notMem _ hf

theorem triple_cost (h : Approx f d) (ht : Triple f e) : 1 ≤ 3*e+d := by
  obtain ⟨A,B,C,he,_,hac,hbc,ha,hb,hc⟩ := ht
  have heq : C = (A ∪ B)ᶜ := by
    ext i
    constructor
    · intro hi hi'
      exact hi'.elim (fun x => disjoint_left.mp hac x hi) (fun y => disjoint_left.mp hbc y hi)
    · intro hi
      have hu : i ∈ A ∪ B ∪ C := by rw [he]; trivial
      exact hu.resolve_left hi
  rw [heq,complement h] at hc
  linarith [union_bound h A B]

theorem subcritical (h : Approx f d) (hs : Split f e) (he : 0 ≤ e)
    (hm : 3*e+d < 1) : ∃ U, Tracks f U :=
  extract h hs (by linarith) (by linarith [h.1]) fun ht => hm.not_ge (triple_cost h ht)

end MVRepair
