import Discrimination

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock
namespace Setup
variable (D : Setup ι) {w : List ℝ}

theorem whole_program {T : D.R.Tube} (hl : ∀ i, whole (T.l i)) (hu : ∀ i, whole (T.u i))
    {p} (hw : T.Program p w) : ∀ z ∈ w, whole z := by
  induction hw with
  | stop => simp
  | @rise s i w _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    obtain ⟨a,ha⟩ := hl i
    obtain ⟨b,hb⟩ := D.hr i
    exact ⟨a+b,by rw [Bank.Tube.high,ha,hb,Int.cast_add]⟩
  | @fall s i w _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    obtain ⟨a,ha⟩ := hu i
    obtain ⟨b,hb⟩ := D.hr i
    exact ⟨a-b,by rw [Bank.Tube.low,ha,hb,Int.cast_sub]⟩

variable [Fintype ι]

def short (u : List ℝ) :=
  u.length ≤ Fintype.card ι ∧ (∀ z ∈ u, whole z ∧ D.a ≤ z ∧ z ≤ D.b) ∧
  pending D.x u D.cs = [] ∧ D.l ≤ D.R.run D.p u ∧ D.R.run D.p u ≤ D.u

theorem cost_preserved (u : List ℝ) (g h : ι → ℝ) (c : ℝ) (hs : D.R.seated D.x D.p)
    (ha : (D.a:ℝ) ≤ D.x) (hb : D.x ≤ D.b) (hu : D.short u) :
    D.ok (drive D.x u D.cs) ∧
    D.contrast g h c (drive D.x u D.cs) = D.contrast g h c u := by
  obtain ⟨_,hw,hc,hl,hr⟩ := hu
  have ht := deadline.mpr hc
  obtain ⟨he,hd⟩ := tracks ht hs
  exact ⟨⟨Clock.legal,script ht (show D.x ∈ Set.Icc (D.a:ℝ) D.b from ⟨ha,hb⟩)
    (fun z hz => (hw z hz).2),by rwa [he],by rwa [he]⟩,by simp only [contrast,response,he,hd]⟩

theorem compression (g h : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hp : D.R.regular D.p)
    (hs : D.R.seated D.x D.p) (ha : (D.a:ℝ) ≤ D.x) (hb : D.x ≤ D.b) (hw : D.ok w) :
    ∃ u, D.short u ∧ D.contrast g h c w ≤ D.contrast g h c u := by
  obtain ⟨v,hv,hm⟩ := D.discriminate g h c hw
  obtain ⟨hl,hr,h₁,h₂⟩ := D.valid hv
  let q := D.R.run D.p v
  have hq := D.R.run_regular hp v
  let T : D.R.Tube := ⟨q,q,le_rfl,hq,hq⟩
  obtain ⟨u,hu,hn⟩ := T.produce hp
  have he : D.R.run D.p u = D.R.run D.p v :=
    le_antisymm (T.writes hu).2 (T.writes hu).1
  have ht := T.compulsory hu hp hs (v := v) ⟨le_rfl,le_rfl⟩
  have hg := D.whole_program (T := T) (D.end_grid hv) (D.end_grid hv) hu
  have hb' := ht.confined (show D.x ∈ Set.Icc (D.a:ℝ) D.b from ⟨ha,hb⟩) hr
  refine ⟨u,⟨hn,fun z hz => ⟨hg z hz,hb' z hz⟩,deadline.mp (necessary ht hl),
    by rwa [he],by rwa [he]⟩,(hm w hw).trans ?_⟩
  simp only [contrast,response,he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Toll.length.optimal ht) hc) _

theorem short_test (g h : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hp : D.R.regular D.p)
    (hs : D.R.seated D.x D.p) (ha : (D.a:ℝ) ≤ D.x) (hb : D.x ≤ D.b) (z : ℝ) :
    (∃ w, D.ok w ∧ z ≤ D.contrast g h c w) ↔ ∃ u, D.short u ∧ z ≤ D.contrast g h c u := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨u,hu,hh⟩ := D.compression g h hc hp hs ha hb hv
    exact ⟨u,hu,he.trans hh⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨hv,hh⟩ := D.cost_preserved u g h c hs ha hb hu
    exact ⟨_,hv,he.trans_eq hh.symm⟩

end Setup
end Grid
end Memory
