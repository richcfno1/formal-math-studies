import Bands

/-! No lower reports means no information about prevalence. Otherwise the
frontier is closed and has active path witnesses at both ends. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def Informative (B : Box ι) := ∃ i j z, z ∈ B.lo i j

variable {B : Box ι} {p : ℝ}

theorem anchor_path (h : Informative B) : (records B).Nonempty := by
  obtain ⟨i,j,z,hz⟩ := h
  refine ⟨(i,j,-Real.log z),(mem_records _ _ _).mpr (direct _ ?_ _)⟩
  exact mem_image.mpr ⟨z,hz,rfl⟩

theorem unanchored (h : Regular B) (hn : ¬ Informative B) :
    Realizes B p ↔ Inside p := by
  refine ⟨fun hv => hv.1,fun hp => ?_⟩
  let bounds := univ.biUnion fun i => univ.biUnion fun j =>
    (B.hi i j).image fun c => -Real.log c
  obtain ⟨M,hM⟩ := bounds.exists_le
  let x (i : ι) := min (ceiling B p i) (-M/2)
  have he : Potential (graph B) (signed x) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ c hc
    cases a <;> cases b <;> simp only [graph,notMem_empty,mem_image] at hc
    · obtain ⟨z,hz,rfl⟩ := hc
      have hm : -Real.log z ≤ M := hM _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
        ⟨j,mem_univ _,mem_image.mpr ⟨z,hz,rfl⟩⟩⟩)
      change x j ≤ -x i + Real.log z
      unfold x
      linarith [min_le_right (ceiling B p i) (-M/2),min_le_right (ceiling B p j) (-M/2)]
    · obtain ⟨z,hz,_⟩ := hc; exact False.elim (hn ⟨i,j,z,hz⟩)
  obtain ⟨q,hq,_⟩ := (log_lift h hp).mpr ⟨he,fun i => min_le_left _ _⟩
  exact ⟨hp,q,hq⟩

theorem endpoints (h : Regular B) (hn : Informative B) (hc : compatible B) :
    Realizes B (lower B) ∧ Realizes B (upper B) ∧
    (∃ r ∈ records B, low B r = lower B) ∧ (∃ r ∈ records B, high B r = upper B) := by
  have he := anchor_path hn
  have ho := open_ends h he
  exact ⟨(closed_range h he).mpr ⟨hc.1,le_rfl,hc.2⟩,
    (closed_range h he).mpr ⟨hc.1,hc.2,le_rfl⟩,(lower_hit B).resolve_left ho.1.ne',
    (upper_hit B).resolve_left ho.2.ne⟩

def Reject (B : Box ι) :=
  (∃ i a, a ∈ routes (graph B) i i ∧ a < 0) ∨
  (∃ r ∈ records B, ¬ passes B r) ∨
  (∃ r ∈ records B, ∃ s ∈ records B, high B s < low B r)

theorem rejection_iff (h : Regular B) :
    (¬ ∃ p, Realizes B p) ↔ Reject B := by
  rw [← compatible_iff h]
  constructor
  · intro hc
    by_cases hs : structural B
    · have hgap : upper B < lower B := lt_of_not_ge fun hl => hc ⟨hs,hl⟩
      rcases lower_hit B with h₁|⟨r,hr,hl⟩ <;> rcases upper_hit B with h₂|⟨s,ht,hu⟩
      · linarith
      · have he := (open_ends h ⟨s,ht⟩).1; linarith
      · have he := (open_ends h ⟨r,hr⟩).2; linarith
      · exact .inr (.inr ⟨r,hr,s,ht,by linarith⟩)
    · unfold structural Clean at hs
      push Not at hs
      by_cases hb : Clean (routes (graph B))
      · exact .inr (.inl (hs hb))
      · unfold Clean at hb; push Not at hb; exact .inl hb
  · rintro (⟨i,a,ha,he⟩|⟨r,hr,hf⟩|⟨r,hr,s,hs,hg⟩) ⟨⟨hc,hp⟩,hl⟩
    · exact he.not_ge (hc i a ha)
    · exact hf (hp r hr)
    · exact hg.not_ge (((lower_iff.mp hl).2 r hr).trans ((upper_iff.mp le_rfl).2 s hs))

end Panel
