import Eliminate
import Proximity

/-! An attained finite price for all upper pair budgets. -/

noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

variable (U : V → Profile X I) (B : Budget V) (w : V → I → ℝ)

def soften (r : ℝ) (u : V) : Profile X I :=
  ⟨(U u).site, fun i => (U u).cap i + r*w u i⟩

def affordable (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ P, near T (soften U w r) B r P

def routeScore (a b : V × I) (p : ℝ × ℝ) :=
  (T.d ((U a.1).site a.2) ((U b.1).site b.2) - (U a.1).cap a.2 - (U b.1).cap b.2 - p.1) /
    (w a.1 a.2 + w b.1 b.2 + p.2)

variable [Fintype I] [Fintype V]

abbrev Entry (V I : Type) := (V × I) × (V × I) × (ℝ × ℝ)

def listing : Finset (Entry V I) := by
  classical
  exact Finset.univ.biUnion fun a : V × I => Finset.univ.biUnion fun b : V × I =>
    (allOptions B a.1 b.1).image fun p => (a,b,p)

theorem mem_listing {a b : V × I} {p : ℝ × ℝ} :
    (a,b,p) ∈ listing (I:=I) B ↔ p ∈ allOptions B a.1 b.1 := by
  classical
  rcases a with ⟨u,i⟩
  rcases b with ⟨v,j⟩
  rcases p with ⟨c,t⟩
  simp [listing]

variable [Nonempty V] [Nonempty I]

theorem listing_nonempty : (listing (I:=I) B).Nonempty := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨((u,i),(u,i),0), (mem_listing B).mpr (stay_available B _ u)⟩

def quoteRoute (e : Entry V I) := routeScore T U w e.1 e.2.1 e.2.2

def roadPrice := max 0 ((listing B).sup' (listing_nonempty B) (quoteRoute T U w))

variable (hw : ∀ u i, 0 < w u i)
include hw

omit [Fintype I] [Fintype V] [Nonempty I] [Nonempty V] in
theorem score_path {u v : V} {b t : ℝ} (h : Route B u v b t) (i j : I) (r : ℝ) :
    routeScore T U w (u,i) (v,j) (b,t) ≤ r ↔
      T.d ((U u).site i) ((U v).site j) ≤
        (soften U w r u).cap i + (soften U w r v).cap j + (b+r*t) := by
  have ht := (route_nonneg B h).2
  simp only [routeScore, soften]
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (add_pos (hw u i) (hw v j)) ht)]
  constructor <;> intro he <;> linarith

theorem price_condition (r : ℝ) :
    affordable T U B w r ↔ roadPrice T U B w ≤ r := by
  rw [roadPrice, max_le_iff, Finset.sup'_le_iff]
  constructor
  · rintro ⟨hr,P,hp⟩
    refine ⟨hr, ?_⟩
    rintro ⟨⟨u,i⟩,⟨v,j⟩,b,t⟩ he
    have h : Route B u v b t := options_sound B ((mem_listing B).mp he)
    exact (score_path T U B w hw h i j r).mpr (path_necessary T _ B r hp u v b t h i j)
  · rintro ⟨hr,hl⟩
    refine ⟨hr, (upper_iff T _ B hr).mpr ?_⟩
    intro u v b t h i j
    obtain ⟨⟨c,s⟩,hc,hcs⟩ := route_reduction B h
    have ht : Route B u v c s := options_sound B hc
    have hd := (score_path T U B w hw ht i j r).mp
      (hl ((u,i),(v,j),c,s) ((mem_listing B).mpr hc))
    have hc' : c ≤ b := hcs.1
    have hs' : s ≤ t := hcs.2
    simp only [soften] at hd ⊢
    linarith [mul_le_mul_of_nonneg_left hs' hr]

theorem upper_minimax :
    affordable T U B w (roadPrice T U B w) ∧
    (∀ r, affordable T U B w r → roadPrice T U B w ≤ r) ∧
    (0 < roadPrice T U B w → ∃ u v b t i j, Route B u v b t ∧
      roadPrice T U B w = routeScore T U w (u,i) (v,j) (b,t)) := by
  refine ⟨(price_condition T U B w hw _).mpr le_rfl, fun r => (price_condition T U B w hw r).mp,
    ?_⟩
  intro hr
  obtain ⟨⟨⟨u,i⟩,⟨v,j⟩,b,t⟩,he,hq⟩ :=
    Finset.exists_mem_eq_sup' (listing_nonempty B) (quoteRoute T U w)
  refine ⟨u,v,b,t,i,j,options_sound B ((mem_listing B).mp he),?_⟩
  rw [roadPrice, hq, max_eq_right]
  · rfl
  rw [roadPrice, hq] at hr
  exact le_of_lt (lt_max_iff.mp hr |>.resolve_left (lt_irrefl _))

end Graft
