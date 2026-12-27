import Pairs

/-! Matching the universal bound by two parallel monomials. -/
open Set
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}

def TwoSafe (d : I → ℕ) (θ : I → ℝ) (β : ℝ) : Prop :=
  ∀ m > 0, ∀ (k : Bool → ℕ) (q a x : Bool → ℝ), Admitted d θ k q a →
    Equilibrium (parallel m) k q a x → ∀ y ∈ parallel m, β * cost k a x ≤ cost k a y

theorem safe_two (h : Safe d θ β) : TwoSafe d θ β :=
  fun m _ k q a x ha => h k q a (parallel m) ha (fun _ hz => hz.1) x

theorem witness_ceiling {γ : ℝ} (hw : Witness d θ β) (h : TwoSafe d θ γ) : γ ≤ β := by
  obtain ⟨m,hm,k,q,a,x,y,ha,hx,hy,hp,he⟩ := hw
  exact (mul_le_mul_iff_left₀ hp).mp ((h m hm k q a x ha hx y hy).trans_eq he)

theorem support_weaken (h : Supports d θ p β) {γ : ℝ} (hg : γ ≤ β) :
    Supports d θ p γ :=
  ⟨h.1,h.2.1,fun i => hg.trans (h.2.2 i)⟩

theorem bracket_optimum (hc : Catalog d θ) (hs : Supports d θ p β) (h : Bracket d θ p β) :
    IsGreatest {γ | Safe d θ γ} β :=
  ⟨support_safe hc hs,fun _ hg => witness_ceiling (bracket_witness hc hs h) (safe_two hg)⟩

theorem safe_exists [Fintype I] (hc : Catalog d θ) :
    ∃ p β, 0 < β ∧ Supports d θ p β ∧ Bracket d θ p β ∧
      IsGreatest {γ | Safe d θ γ} β ∧ Witness d θ β := by
  obtain ⟨p,β,hs,hh,hβ⟩ := bracket_exists hc
  exact ⟨p,β,hβ,hs,hh,bracket_optimum hc hs hh,bracket_witness hc hs hh⟩

theorem two_support [Fintype I] (hc : Catalog d θ) (h : TwoSafe d θ β) :
    ∃ p, Supports d θ p β := by
  obtain ⟨p,_,_,hs,_,_,hw⟩ := safe_exists hc
  exact ⟨p,support_weaken hs (witness_ceiling hw h)⟩

theorem safe_iff [Fintype I] (hc : Catalog d θ) :
    Safe d θ β ↔ ∃ p, Supports d θ p β :=
  ⟨fun h => two_support hc (safe_two h),fun ⟨_,hp⟩ => support_safe hc hp⟩

theorem two_iff [Fintype I] (hc : Catalog d θ) :
    TwoSafe d θ β ↔ Safe d θ β :=
  ⟨fun h => (safe_iff hc).mpr (two_support hc h),safe_two⟩

theorem active_bound (hc : Catalog d θ) {i : I} (hi : Active d θ p β i)
    {u γ : ℝ} (hs : Supports d θ u γ) (hp : 0 < p) :
    γ ≤ β + (u-p)*θ i*(1-touch (d i) (p*θ i)) := by
  have h := support_line hc hs i (touch_nonneg (d i) (mul_pos hp (hc.1 i)).le)
  unfold Active dual line at hi
  unfold line at h
  linarith only [h,hi]

theorem multiplier_unique (hc : Catalog d θ) (hs : Supports d θ p β)
    (h : Bracket d θ p β) {u : ℝ} (hu : Supports d θ u β) : u = p := by
  obtain ⟨⟨i,hi,hl⟩,hr⟩ := h
  have hlo : p ≤ u := by
    rcases hl.eq_or_lt with he|hl
    · simp [Active,dual,line,he] at hi
      exact hs.2.1.trans (hi.trans_le (cap hc hu))
    by_contra! hlt
    have hn := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (hc.1 i))
      (sub_pos.mpr hl)
    linarith only [hn,active_bound hc hi hu hs.1]
  refine le_antisymm ?_ hlo
  rcases hs.2.1.eq_or_lt with rfl|hp
  · exact hu.2.1
  obtain ⟨j,hj,hj'⟩ := hr.resolve_left hp.ne
  have hgt := hj'.lt_of_ne (active_strict hc hs hj hp).symm
  by_contra! hlt
  have hn := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hlt) (hc.1 j)) (sub_neg.mpr hgt)
  linarith only [hn,active_bound hc hj hu hs.1]

end Wardrop
