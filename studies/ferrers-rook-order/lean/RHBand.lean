import RHStability

/-! # Recognizing the maximizing root multiset -/

namespace Rook
open Finset
noncomputable section
variable {M : Multiset ℤ}

/-- Outside two adjacent levels the only roots are required steps to
the central interval. Each such forced step occurs exactly once. -/
def Band (M : Multiset ℤ) :=
  ∃ d : ℤ, ∀ x ∈ M,
    (x < d → 1 ≤ x ∧ M.count x = 1) ∧
    (d+1 < x → x ≤ 0 ∧ M.count x = 1)

theorem band_final : Band M ↔ Final M := by
  classical
  constructor
  · rintro ⟨d,h⟩ x hx y hy hl hr
    by_contra! hxy
    by_cases hd : x < d
    · obtain ⟨hx',hc⟩ := (h x hx).1 hd
      rcases hl with hl | hl
      · omega
      have := (hl _ hy).2 hx'
      omega
    obtain ⟨hy',hc⟩ := (h y hy).2 (by omega)
    rcases hr with hr | hr
    · omega
    have := (hr _ hx).1 hy'
    omega
  intro hf
  by_cases he : ∃ z ∈ M, Loose M z
  · let S := M.toFinset.filter (Loose M)
    obtain ⟨z,hz,hz'⟩ := he
    obtain ⟨d,hd,hmin⟩ := exists_min_image S id
      ⟨z,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz,hz'⟩⟩
    have hd' := mem_filter.mp hd
    have hd0 := Multiset.mem_toFinset.mp hd'.1
    have hi (t : ℤ) (ht : t ∈ M) (h : Loose M t) : d ≤ t ∧ t ≤ d+1 :=
      ⟨hmin t (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ht,h⟩),hf _ hd0 _ ht hd'.2 h⟩
    refine ⟨d,fun t ht => ?_⟩
    have hct := Multiset.count_pos.mpr ht
    have hcount (hn : t < d ∨ d+1 < t) : M.count t = 1 := by
      by_contra hne
      have := hi t ht (Or.inl (by omega))
      omega
    constructor
    · intro hl
      refine ⟨?_,hcount (.inl hl)⟩
      by_contra! hn
      obtain ⟨x,hx,hx'⟩ := exists_min_image M.toFinset id
        ⟨t,Multiset.mem_toFinset.mpr ht⟩
      have hx0 : x ≤ t := hx' _ (Multiset.mem_toFinset.mpr ht)
      have hm (s : ℤ) (hs : s ∈ M) : x ≤ s := hx' _ (Multiset.mem_toFinset.mpr hs)
      have := hi x (Multiset.mem_toFinset.mp hx) (Or.inr fun s hs =>
        ⟨fun _ => hm s hs,fun _ => by omega⟩)
      omega
    · intro hr
      refine ⟨?_,hcount (.inr hr)⟩
      by_contra! hn
      obtain ⟨x,hx,hx'⟩ := exists_max_image M.toFinset id
        ⟨t,Multiset.mem_toFinset.mpr ht⟩
      have hx0 : t ≤ x := hx' _ (Multiset.mem_toFinset.mpr ht)
      have hm (s : ℤ) (hs : s ∈ M) : s ≤ x := hx' _ (Multiset.mem_toFinset.mpr hs)
      have := hi x (Multiset.mem_toFinset.mp hx) (Or.inr fun s hs =>
        ⟨fun _ => by omega,fun _ => hm s hs⟩)
      omega
  refine ⟨0, fun z hz => ?_⟩
  by_cases hc : 2 ≤ M.count z
  · exact False.elim (he ⟨z,hz,Or.inl hc⟩)
  have hcc := Multiset.count_pos.mpr hz
  by_cases h0 : z ≤ 0
  · obtain ⟨x,hx,hx'⟩ := exists_min_image M.toFinset id ⟨z,Multiset.mem_toFinset.mpr hz⟩
    have hx0 : x ≤ z := hx' _ (Multiset.mem_toFinset.mpr hz)
    exact False.elim (he ⟨x,Multiset.mem_toFinset.mp hx,Or.inr fun s hs =>
      ⟨fun _ => hx' _ (Multiset.mem_toFinset.mpr hs),fun _ => by omega⟩⟩)
  obtain ⟨x,hx,hx'⟩ := exists_max_image M.toFinset id ⟨z,Multiset.mem_toFinset.mpr hz⟩
  have hx0 : z ≤ x := hx' _ (Multiset.mem_toFinset.mpr hz)
  exact False.elim (he ⟨x,Multiset.mem_toFinset.mp hx,Or.inr fun s hs =>
    ⟨fun _ => by omega,fun _ => hx' _ (Multiset.mem_toFinset.mpr hs)⟩⟩)

end
end Rook
