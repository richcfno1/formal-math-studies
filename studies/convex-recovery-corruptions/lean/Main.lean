import ThreeSites
import Stability

/-! Optimal recovery of univariate convex Lipschitz functions under
marked erasures, arbitrary replacements and heterogeneous noise. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

variable {ε : ℝ}

def price (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ) :=
  sInf {R | Recover s x δ u v R}

theorem threshold (hs : Sites s x) (he : Errors s δ) :
    (∃ R, Recover s x δ u v R) ↔ u+v+v < #s := by
  constructor
  · rintro ⟨R,hR⟩
    exact lt_of_not_ge fun hm => impossible he hm hR
  intro hm
  obtain ⟨i,_,hi⟩ := exists_max_image s δ (card_pos.mp (by omega))
  refine ⟨δ i+1,(recovery hs he).mpr ?_⟩
  intro d hd t ht a ha
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ s ⊆ d from
    fun hh => hm.not_ge ((card_le_card hh).trans hd))
  have hh := (mem_sdiff.mp hj).1
  have h1 := hs j hh
  have h2 := hi j hh
  refine ⟨j,hj,?_⟩
  rcases le_total (x j) t with h|h
  · rw [risk_left h]
    nlinarith [ha.2,ht.2,h1.1]
  rw [risk_right h]
  nlinarith [ha.1,ht.1,h1.2]

theorem optimal (hs : Sites s x) (he : Errors s δ) (hm : u+v+v < #s) :
    IsLeast {R | Recover s x δ u v R} (price s x δ u v) ∧
    Valid s x δ u v (price s x δ u v) (center s x δ u v (price s x δ u v)) := by
  have hn : {R | Recover s x δ u v R}.Nonempty := (threshold hs he).mpr hm
  have hb : BddBelow {R | Recover s x δ u v R} := by
    refine ⟨0,?_⟩
    intro R hR
    obtain ⟨i,hi,hh⟩ := (recovery hs he).mp hR ∅ (by simp) 0 ⟨le_rfl,zero_le_one⟩
      0 ⟨le_rfl,zero_le_one⟩
    exact ((he i (mem_sdiff.mp hi).1).trans (risk_nonneg
      (show UnitI 0 from ⟨le_rfl,zero_le_one⟩))).trans hh
  have hr : Recover s x δ u v (price s x δ u v) := by
    rw [recovery hs he]
    intro d hd t ht a ha
    by_contra! hbad
    obtain ⟨z,hz,hz'⟩ := margin (y:=fun i => risk (x i) (δ i) t a) hbad
    obtain ⟨R,hR,hr⟩ := exists_lt_of_csInf_lt hn hz
    obtain ⟨i,hi,hw⟩ := (recovery hs he).mp hR d hd t ht a ha
    exact hr.not_ge ((hz' i hi).trans hw)
  exact ⟨⟨hr,fun _ h => csInf_le hb h⟩,hr.diameter.center⟩

theorem separated (b : Blocks m (u+v+v+1) q w) (hr : 0 ≤ r) (hτ : Spacing m τ) :
    IsLeast {R | CanDo m u v r τ R} (r+radius (u+v+v+1) q w τ) ∧
    (∀ x, Plan m (u+v+v+1) τ R x ↔
      Grid m x ∧ Separated m x τ ∧ Recover (range m) x (fun _ => r) u v (r+R)) := by
  refine ⟨⟨(design_iff b hτ hr).mpr le_rfl,fun _ h => (design_iff b hτ hr).mp h⟩,?_⟩
  intro x
  exact ⟨fun p => ⟨p.grid,p.sep,(stride p.grid b.size.2 hr).mpr p.layout⟩,
    fun ⟨hx,hs,hc⟩ => ⟨hx,hs,(stride hx b.size.2 hr).mp hc⟩⟩

theorem unrestricted (hm : u+v+v+1 ≤ m) (hr : 0 ≤ r) :
    let h := u+v+v+1
    (∃ x, Grid m x ∧ Recover (range m) x (fun _ => r) u v R) ↔
    r+base (m/h) ≤ R := free_iff (quotient hm (by omega)) hr

theorem uniform_stability (b : Blocks m (u+v+v+1) q w) (hr : 0 ≤ r) (ha : base q ≤ R) :
    (∀ x, Grid m x → Recover (range m) x (fun _ => r) u v (r+R) →
      ∃ y, Grid m y ∧ Recover (range m) y (fun _ => r) u v (r+base q) ∧
        ∀ i < m, |x i-y i| ≤ ε) ↔ ∀ k < q, drift q k R ≤ ε := by
  rw [← stability b ha]
  constructor
  · intro h x p
    obtain ⟨y,hy,hc,he⟩ := h x p.grid ((stride p.grid b.size.2 hr).mpr p.layout)
    exact ⟨y,⟨hy,hy.sep,(stride hy b.size.2 hr).mp hc⟩,he⟩
  intro h x hx hc
  obtain ⟨y,p,he⟩ := h x ⟨hx,hx.sep,(stride hx b.size.2 hr).mp hc⟩
  exact ⟨y,p.grid,(stride p.grid b.size.2 hr).mpr p.layout,he⟩

end
end Recovery
