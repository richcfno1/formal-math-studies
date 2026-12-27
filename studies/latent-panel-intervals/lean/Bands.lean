import Consensus

/-! Exact feasibility of extra calibration bands on all loadings at a
given prevalence, with a constructive graph extension. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def Enclosed (f : Arcs (Vertex ι)) (b : Vertex ι → ℝ) :=
  ∀ i j a, a ∈ routes f i j → -b (mirror j) ≤ b i + a

theorem full_caps (f : Arcs (Vertex ι)) (hf : Paired f) (b : Vertex ι → ℝ) :
    (∃ x, Potential f (signed x) ∧ ∀ i, signed x i ≤ b i) ↔
    Clean (routes f) ∧ Enclosed f b := by
  constructor
  · rintro ⟨x,hx,hu⟩
    have hd : Potential (routes f) (signed x) := routed _ hx _
    refine ⟨fun i a ha => by linarith [hd i i a ha],fun i j a ha => ?_⟩
    have he : signed x (mirror j) = -signed x j := by
      rcases j with ⟨t,j⟩; cases t <;> simp [mirror,signed]
    linarith [hu i,hu (mirror j),hd i j a ha]
  · rintro ⟨hc,he⟩
    refine ⟨_,centered_potential f hf (wave_potential f b hc),fun i => ?_⟩
    obtain ⟨j,a,ha,hj⟩ := wave_root f b (mirror i)
    have hs := he j _ a ha
    have hi : mirror (mirror i) = i := by rcases i with ⟨t,i⟩; cases t <;> rfl
    rw [hi] at hs
    rw [centered_eq]
    linarith [wave_cap f b i]

def ceilings (B : Box ι) (p : ℝ) (l u : ι → ℝ) : Vertex ι → ℝ
  | (true,i) => min (ceiling B p i) (Real.log (u i))
  | (false,i) => -Real.log (l i)

def Calibrated (B : Box ι) (l u : ι → ℝ) (p : ℝ) :=
  Inside p ∧ ∃ q, Matches B p q ∧ ∀ i, l i ≤ loading p q i ∧ loading p q i ≤ u i

variable {B : Box ι} {p : ℝ} {l u : ι → ℝ}

/-- Both the base graph and its routes are independent of the new bands. -/
theorem calibration_iff (h : Regular B) (hl : ∀ i, 0 < l i) (hu : ∀ i, 0 < u i) :
    Calibrated B l u p ↔ Inside p ∧ Clean (routes (graph B)) ∧
      Enclosed (graph B) (ceilings B p l u) := by
  rw [← full_caps _ (graph_paired h)]
  constructor
  · rintro ⟨hp,q,hq,hb⟩
    obtain ⟨hx,hc⟩ := (log_lift h hp).mp ⟨q,hq,rfl⟩
    refine ⟨hp,_,hx,?_⟩
    rintro ⟨s,i⟩
    cases s
    · exact neg_le_neg ((Real.log_le_log_iff (hl i) (loading_pos hp q i)).mpr (hb i).1)
    · exact le_min (hc i) ((Real.log_le_log_iff (loading_pos hp q i) (hu i)).mpr (hb i).2)
  · rintro ⟨hp,x,hx,hc⟩
    obtain ⟨q,hq,rfl⟩ := (log_lift h hp).mpr ⟨hx,fun i => (hc (plus i)).trans
      (min_le_left _ _)⟩
    refine ⟨hp,q,hq,fun i => ?_⟩
    exact ⟨(Real.log_le_log_iff (hl i) (loading_pos hp q i)).mp
      (neg_le_neg_iff.mp (hc (minus i))),(Real.log_le_log_iff (loading_pos hp q i) (hu i)).mp
        ((hc (plus i)).trans (min_le_right _ _))⟩

/-- Every prevalence between two feasible calibrations is feasible.
The two endpoint laws need not have the same latent conditional rates. -/
theorem calibrated_interval (h : Regular B)
    {a b : ℝ} (ha : Calibrated B l u a) (hb : Calibrated B l u b)
    (h₁ : a ≤ p) (h₂ : p ≤ b) : Calibrated B l u p := by
  have hr : Realizes B p := by
    obtain ⟨ia,qa,ma,_⟩ := ha
    obtain ⟨ib,qb,mb,_⟩ := hb
    obtain ⟨_,hs,la,_⟩ := (identified (p := a) h).mp ⟨ia,qa,ma⟩
    obtain ⟨_,_,_,ub⟩ := (identified (p := b) h).mp ⟨ib,qb,mb⟩
    exact (identified h).mpr ⟨⟨ia.1.trans_le h₁,h₂.trans_lt ib.2⟩,hs,la.trans h₁,h₂.trans ub⟩
  obtain ⟨hp,q,hq⟩ := hr
  obtain ⟨ia,qa,ma,ca⟩ := ha
  obtain ⟨ib,qb,mb,cb⟩ := hb
  obtain ⟨d,hd,he⟩ := median_law h ia hp ib ma hq mb
  have hm : mid a p b = p := le_antisymm
    (mid_le.mpr (.inl ⟨h₁,le_rfl⟩)) (mid_ge.mpr (.inr (.inr ⟨le_rfl,h₂⟩)))
  rw [hm] at he hd
  refine ⟨hp,d,hd,fun i => ?_⟩
  rw [he]
  exact ⟨mid_ge.mpr (.inr (.inl ⟨(ca i).1,(cb i).1⟩)),
    mid_le.mpr (.inr (.inl ⟨(ca i).2,(cb i).2⟩))⟩

end Panel
