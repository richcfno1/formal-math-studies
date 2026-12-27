import BlindInterval
/-! Simultaneous sharp bounds, robust provisioning and the inverse
interpretation of the attainable deficit curve. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

variable {Ω : Type*} [Fintype Ω]

/-- All attainable lower-tail guarantees and all deficit thresholds.
Every witness against a finite lottery is one fixed input. -/
theorem minimax (a : ι → ℝ) (hb : Profile β) :
    (∀ h, Feasible β h →
      Floor a β (residual (water a) a h) ∧
      ∀ t, deficit (residual (water a) a h) t ≤ envelope a β t) ∧
    (∀ P : Lottery ι Ω, ∃ H, H.length = Fintype.card ι ∧
      Ladder β univ [] H ∧ Feasible β H ∧
      Witnesses a β (residual (average P) a H) ∧
      ∀ t, envelope a β t ≤ expected P a H t) := by
  refine ⟨fun _ hf => ⟨water_floor a hb hf,universal_upper a hb hf⟩,fun P => ?_⟩
  obtain ⟨H,hL,hw⟩ := adversary (average P) a hb
  refine ⟨_,?_,hL,ladder_feasible hb hL,hw,fun t =>
    (witnesses_deficit hw t).trans (deficit_jensen P a H t)⟩
  simpa using ladder_length hL

/-- The installation and online scheduler can both be chosen in advance
of the anonymous benchmark and the loss threshold. -/
theorem provision [Nonempty ι] {l u : ι → ℝ} {B : ℝ}
    (hlu : ∀ i, l i ≤ u i) (hlo : total l ≤ B) (hhi : B ≤ total u) :
    ∃ w, let a := clamp l u w
      Design l u B a ∧ ∀ β, Profile β →
      (∀ h, Feasible β h → ∀ t, deficit (residual (water a) a h) t ≤ envelope a β t) ∧
      (∀ x, Design l u B x → ∀ P : Lottery ι Ω,
        ∃ H, Ladder β univ [] H ∧ Feasible β H ∧
          ∀ t, envelope a β t ≤ expected P x H t) := by
  obtain ⟨w,ha⟩ := clamp_exists hlu hlo hhi
  refine ⟨w,ha,fun _ hb => ⟨fun _ h => universal_upper _ hb h,fun x hx P => ?_⟩⟩
  obtain ⟨H,hL,hf,_,ht⟩ := all_thresholds P x hb
  exact ⟨H,hL,hf,fun t => (clamp_best ha hx hb t).trans (ht t)⟩

theorem overload_budget (a : ι → ℝ) (hb : Profile β) (t B : ℝ) :
    (∃ R, ∀ h, Feasible β h → deficit (residual R a h) t ≤ B) ↔
      ∀ k ≤ Fintype.card ι, k*t - B ≤ tail a β k := by
  constructor
  · rintro ⟨R,hr⟩ k hk
    obtain ⟨H,hL,hw⟩ := adversary R a hb
    have hh := hr H (ladder_feasible hb hL)
    linarith only [envelope_piece a β t hk,witnesses_deficit hw t,hh]
  · intro h
    obtain ⟨k,hk,he⟩ := envelope_attained a β t
    exact ⟨water a,fun _ hf => (universal_upper a hb hf t).trans
      (by linarith only [h k hk,he])⟩

/-- Even the entire positive-intensity single-machine guarantee cannot
identify a spread in the blind interval. -/
theorem indistinguishable (ht : 0 ≤ t) (ht' : t ≤ 10) (hu : 0 ≤ u) (hu' : u ≤ 10) :
    (∀ c > 0, ∀ z, (∃ R, Safe (triple t) (flat c) R z) ↔
      (∃ R, Safe (triple u) (flat c) R z)) ↔ max t (10/3) = max u (10/3) := by
  rw [← blind_interval ht ht' hu hu']
  have hn : 0 < Fintype.card (Option Bool) := by rw [three_card]; decide
  constructor
  · intro h c hc
    have h₁ := h c hc (tail (triple t) (flat c) 1)
    have h₂ := h c hc (tail (triple u) (flat c) 1)
    rw [safe_iff _ (flat_profile hc.le) hn,safe_iff _ (flat_profile hc.le) hn] at h₁ h₂
    exact le_antisymm (h₁.mp le_rfl) (h₂.mpr le_rfl)
  · intro h c hc z
    rw [safe_iff _ (flat_profile hc.le) hn,safe_iff _ (flat_profile hc.le) hn,h c hc]

end Reserve
