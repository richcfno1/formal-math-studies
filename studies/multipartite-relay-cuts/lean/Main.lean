import Family
import Traffic

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [Nontrivial I]
variable {G : Fabric I V} {d : Demand V}

/-- One high-rate set locks its incident links in every optimal solution. -/
theorem binding (hd : Admissible G d) :
    ∃ k, ∀ f, Routes G (best G) d f → ∀ u v, G.rate k ≤ G.rate (G.group u) →
      G.group u ≠ G.group v →
      load f u v = optimum G*G.weight u*G.weight v ∧
      ∀ a b, G.rate (G.group a) < G.rate k ∨
        (G.group a ≠ G.group u ∧ G.group a ≠ G.group v) →
        f a b u v = 0 ∧ f a b v u = 0 := by
  obtain ⟨k,hk⟩ := at_peak G
  have ht : need (target G) (initial G k) = Cut (budget G (best G)) (initial G k) := by
    rw [best,double]
    exact (div_eq_iff (initial_pos G k).ne').mp hk
  refine ⟨k,?_⟩
  intro f hf u v hu he
  refine ⟨(mandatory hd hf hk hu he).1,?_⟩
  have ha := (mem_initial G k (G.group u)).mpr hu
  rintro a b (hl|⟨h1,h2⟩)
  · exact no_outsider hd hf ht ha (fun e => hl.not_ge ((mem_initial _ _ _).mp e)) he
  · exact no_transit hd hf ht ha he h1 h2

/-- Any nonempty designated set with at least two groups outside it can be the
unique nonempty cut witnessing infeasibility. -/
theorem indispensable (U : Finset I) (hu : U.Nonempty) (hm : U.card + 2 ≤ Fintype.card I) :
    ∃ (h : ℝ) (hn : 0 ≤ h),
      ¬ Routable (twins U) (uniform I h hn) (burst U) ∧
      ∀ W, W ≠ U → need (target (twins U)) W ≤ Cut (budget (twins U) (uniform I h hn)) W := by
  let G := twins U
  let family := univ.filter fun W : Finset I => W ≠ U ∧ W.Nonempty
  have hall : ∀ W, need (target G) W ≤ threshold U * room G W := by
    have ht : 0 ≤ threshold U := (div_pos (by norm_num) (prefix_den U)).le
    have hh := (optimum_iff (twins_demand U) ht).mpr (attained U hu hm).le
    intro W
    rw [← double G ht W]
    exact (exact_cuts _ (twins_demand U)).mp hh W
  let scores := insert (0:ℝ) (family.image fun W => need (target G) W/room G W)
  let h := scores.max' (insert_nonempty _ _)
  have hn : 0 ≤ h := le_max' _ _ (mem_insert_self _ _)
  have hl : h < threshold U := by
    have ht : h ∈ scores := max'_mem _ _
    rcases mem_insert.mp ht with e|e
    · rw [e]
      exact div_pos (by norm_num) (prefix_den U)
    obtain ⟨W,hW,hv⟩ := mem_image.mp e
    obtain ⟨he,hne⟩ := (mem_filter.mp hW).2
    rw [← hv]
    apply (div_lt_iff₀ (room_pos G hne)).mpr
    exact lt_of_le_of_ne (hall W) (mt (unique_tight U hu hm hne).mp he)
  refine ⟨h,hn,?_,?_⟩
  · rw [optimum_iff (twins_demand U),attained U hu hm]
    exact hl.not_ge
  intro W he
  rw [double]
  rcases W.eq_empty_or_nonempty with h0|hne
  · simp [h0,need,room,bulk,squares]
  apply (div_le_iff₀ (room_pos G hne)).mp
  have hs : W ∈ family := mem_filter.mpr ⟨mem_univ _,he,hne⟩
  have hv : need (target G) W / room G W ∈ scores :=
    mem_insert_of_mem (mem_image.mpr ⟨W,hs,rfl⟩)
  exact le_max' _ _ hv

end Relay
