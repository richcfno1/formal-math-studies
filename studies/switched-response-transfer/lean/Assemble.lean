import Ports

/-! A realization at the lower bound for every data set. -/
noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]

variable (D : Record A P Q)

def compress (F : P →ₗ[ℝ] Q) (h : nullPorts D ≤ ker F) (k : range F ≤ outSpace D) :
    (P ⧸ nullPorts D) →ₗ[ℝ] (outSpace D) :=
  (nullPorts D).liftQ (F.codRestrict _ fun p => k ⟨p, rfl⟩) (by
    rw [ker_codRestrict]
    exact h)

def barH := compress D D.H (inf_le_left.trans inf_le_left)
  (le_sup_left.trans le_sup_left)

def barG (a : A) := compress D (D.G a)
  (inf_le_left.trans (inf_le_right.trans (iInf_le _ a)))
  ((le_iSup (fun a => range (D.G a)) a).trans (le_sup_right.trans le_sup_left))

def barRow := (nullPorts D).liftQ D.l inf_le_right

def barCol : outSpace D :=
  ⟨D.r, (span_singleton_le_iff_mem _ _).mp le_sup_right⟩

variable (Y : Submodule ℝ (outSpace D))

abbrev State := (P ⧸ nullPorts D) × Y

def project : State D Y →ₗ[ℝ] outSpace D := (barH D).coprod Y.subtype

theorem project_onto (hc : IsCompl (range (barH D)) Y) :
    range (project D Y) = ⊤ := by
  refine range_eq_top.mpr fun z => ?_
  have hz : z ∈ range (barH D) ⊔ Y := hc.sup_eq_top.symm ▸ mem_top
  obtain ⟨u, ⟨p, rfl⟩, v, hv, he⟩ := mem_sup.mp hz
  exact ⟨(p, ⟨v, hv⟩), he⟩

variable (σ : outSpace D →ₗ[ℝ] State D Y)

def build : Model A P Q (State D Y) where
  J := inl ℝ _ _ ∘ₗ (nullPorts D).mkQ
  K := (outSpace D).subtype ∘ₗ project D Y
  T a := σ ∘ₗ (barG D a ∘ₗ fst ℝ _ _)
  x := σ (barCol D)
  y := barRow D ∘ₗ fst ℝ _ _

theorem build_fits (hs : project D Y ∘ₗ σ = LinearMap.id) :
    observe (build D Y σ) = D := by
  have hσ (u : outSpace D) : project D Y (σ u) = u := LinearMap.congr_fun hs u
  have hh : (observe (build D Y σ)).H = D.H := by
    ext p
    change (barH D ((nullPorts D).mkQ p) + (0 : Y).val).val = D.H p
    rw [Submodule.coe_zero, add_zero]
    rfl
  have hg : (observe (build D Y σ)).G = D.G := by
    funext a
    ext p
    change (project D Y (σ (barG D a ((nullPorts D).mkQ p)))).val = D.G a p
    rw [hσ]
    rfl
  have hr : (observe (build D Y σ)).r = D.r := by
    change (project D Y (σ (barCol D))).val = D.r
    rw [hσ]
    rfl
  have hl : (observe (build D Y σ)).l = D.l := by ext p; rfl
  generalize observe (build D Y σ) = D' at *
  cases D
  cases D'
  simp_all

theorem build_covered (hc : IsCompl (range (barH D)) Y) :
    covered (build D Y σ) := by
  rintro ⟨p, v⟩ hz
  have he : barH D p + v.val = 0 := Subtype.ext (mem_ker.mp hz)
  have hv : v.val ∈ range (barH D) ⊓ Y :=
    ⟨⟨-p, by rw [map_neg, eq_neg_of_add_eq_zero_left he, neg_neg]⟩, v.property⟩
  rw [hc.inf_eq_bot, mem_bot] at hv
  obtain ⟨q, hq⟩ := (nullPorts D).mkQ_surjective p
  exact ⟨q, Prod.ext hq (Subtype.ext hv.symm)⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]

theorem build_tight (hc : IsCompl (range (barH D)) Y)
    (hs : project D Y ∘ₗ σ = LinearMap.id) :
    tight (build D Y σ) := by
  apply (tight_iff _).mpr
  rw [build_fits D Y σ hs]
  refine ⟨?_, ?_, build_covered D Y σ hc⟩
  · ext p
    rw [mem_ker]
    change ((nullPorts D).mkQ p, (0 : Y)) = 0 ↔ _
    simp [mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · change range ((outSpace D).subtype ∘ₗ project D Y) = _
    rw [range_comp, project_onto D Y hc, Submodule.map_top, range_subtype]

theorem attain :
    ∃ (Y : Submodule ℝ (outSpace D)) (M : Model A P Q (State D Y)),
      observe M = D ∧ tight M := by
  obtain ⟨Z, hz⟩ := (range (barH D)).exists_isCompl
  obtain ⟨s, hs⟩ := exists_rightInverse_of_surjective _ (project_onto D Z hz)
  exact ⟨Z, build D Z s, build_fits D Z s hs, build_tight D Z s hz hs⟩

end Response
