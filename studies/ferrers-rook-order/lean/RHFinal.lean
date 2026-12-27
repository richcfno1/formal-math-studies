import RHMove

/-!
# The unique terminal multiset at fixed area

Cancel common entries of two candidate multisets. The one with a
smaller remaining minimum straddles the other's minimum. Both outer
entries are removable, contrary to the local stopping rule.
-/

namespace Rook
open Finset
noncomputable section
variable {M L : Multiset ℤ} {x y : ℤ}

theorem diff_mem (hx : x ∈ M-L) : x ∈ M :=
  Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt (Multiset.mem_sub.mp hx))

theorem first_extra (hc : M.card = L.card) (hne : M ≠ L) :
    ∃ x ∈ M-L, ∀ t ∈ M-L, x ≤ t := by
  have ht : ∃ x, L.count x < M.count x := by
    by_contra! he
    exact hne (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr he) hc.ge)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy,hm⟩ := exists_min_image (M-L).toFinset id
    ⟨x,Multiset.mem_toFinset.mpr (Multiset.mem_sub.mpr hx)⟩
  exact ⟨y,Multiset.mem_toFinset.mp hy,fun t h => hm t (Multiset.mem_toFinset.mpr h)⟩

theorem diff_balance (hc : M.card = L.card) (hs : M.sum = L.sum) :
    (M-L).card = (L-M).card ∧ (M-L).sum = (L-M).sum := by
  have h1 := Multiset.sub_add_inter M L
  have h2 := Multiset.sub_add_inter L M
  rw [Multiset.inter_comm] at h2
  have hh := (congrArg Multiset.card h1).trans (hc.trans (congrArg Multiset.card h2).symm)
  have hh' := (congrArg Multiset.sum h1).trans (hs.trans (congrArg Multiset.sum h2).symm)
  rw [Multiset.card_add,Multiset.card_add] at hh
  rw [Multiset.sum_add,Multiset.sum_add] at hh'
  exact ⟨Nat.add_right_cancel hh,add_right_cancel hh'⟩

theorem straddle (hc : M.card = L.card) (hs : M.sum = L.sum)
    (hx : x ∈ M) (hy : ∀ t ∈ L, y ≤ t) (hlt : x < y) : ∃ z ∈ M, y < z := by
  by_contra! hn
  have h1 := Multiset.sum_lt_sum (s := M) (f := id) (g := fun _ => y) hn ⟨x,hx,hlt⟩
  have h2 := Multiset.sum_map_le_sum_map (s := L) (fun _ => y) id hy
  rw [Multiset.map_id, Multiset.map_const', Multiset.sum_replicate, hc, hs] at h1
  rw [Multiset.map_id, Multiset.map_const', Multiset.sum_replicate] at h2
  exact h1.not_ge h2

theorem no_straddle (hl : Valid L) (hm : Final M) (hc : M.card = L.card) (hs : M.sum = L.sum)
    (hx : x ∈ M-L) (hmin : ∀ t ∈ M-L, x ≤ t)
    (hy : y ∈ L-M) (hymin : ∀ t ∈ L-M, y ≤ t) (hlt : x < y) : False := by
  have hh := diff_balance hc hs
  obtain ⟨z,hz,hmax⟩ := exists_max_image (M-L).toFinset id ⟨x,Multiset.mem_toFinset.mpr hx⟩
  have hz' := Multiset.mem_toFinset.mp hz
  have hmax' (t : ℤ) (ht : t ∈ M-L) : t ≤ z := hmax t (Multiset.mem_toFinset.mpr ht)
  obtain ⟨v,hv,hv'⟩ := straddle hh.1 hh.2 hx hymin hlt
  have hzlt : y < z := hv'.trans_le (hmax' _ hv)
  have hxL : Loose M x := by
    by_cases h2 : 2 ≤ M.count x
    · exact Or.inl h2
    have := Multiset.mem_sub.mp hx
    have hn := Multiset.count_eq_zero.mp (show L.count x = 0 by omega)
    have hx0 : x ≤ 0 := by
      by_contra! he
      exact hn (hl _ (diff_mem hy) _ (by omega))
    refine Or.inr fun t ht => ⟨fun _ => ?_,fun _ => by omega⟩
    by_contra! he
    have he' : t ∉ L := fun h => hn (hl t h _ (by omega))
    have hmem : t ∈ M-L := Multiset.mem_sub.mpr (by
      rw [Multiset.count_eq_zero.mpr he']
      exact Multiset.count_pos.mpr ht)
    exact he.not_ge (hmin t hmem)
  have hzL : Loose M z := by
    by_cases h2 : 2 ≤ M.count z
    · exact Or.inl h2
    have := Multiset.mem_sub.mp hz'
    have hn := Multiset.count_eq_zero.mp (show L.count z = 0 by omega)
    have hz1 : 1 ≤ z := by
      by_contra! he
      exact hn (hl _ (diff_mem hy) _ (by omega))
    refine Or.inr fun t ht => ⟨fun _ => by omega,fun _ => ?_⟩
    by_contra! he
    have he' : t ∉ L := fun h => hn (hl t h _ (by omega))
    have hmem : t ∈ M-L := Multiset.mem_sub.mpr (by
      rw [Multiset.count_eq_zero.mpr he']
      exact Multiset.count_pos.mpr ht)
    exact he.not_ge (hmax' t hmem)
  have := hm x (diff_mem hx) z (diff_mem hz') hxL hzL
  omega

theorem final_unique (hm : Valid M) (hl : Valid L) (fm : Final M) (fl : Final L)
    (hc : M.card = L.card) (hs : M.sum = L.sum) : M = L := by
  by_contra he
  obtain ⟨x,hx,hmin⟩ := first_extra hc he
  obtain ⟨y,hy,hymin⟩ := first_extra hc.symm (Ne.symm he)
  rcases lt_trichotomy x y with h | rfl | h
  · exact no_straddle hl fm hc hs hx hmin hy hymin h
  · exact (Multiset.mem_sub.mp hx).not_ge (Multiset.mem_sub.mp hy).le
  · exact no_straddle hm fl hc.symm hs.symm hy hymin hx hmin h

theorem terminal (hm : Valid M) : ∃ T, Valid T ∧ Final T ∧ Wider M T := by
  induction M using WellFounded.induction (measure fun T => (energy T).toNat).wf with
  | h M ih =>
    by_cases hf : Final M
    · exact ⟨M,hm,hf,rfl,rfl,fun _ => le_rfl⟩
    unfold Final at hf
    push Not at hf
    obtain ⟨x,hx,y,hy,hl,hr,hxy⟩ := hf
    obtain ⟨W,he,hw⟩ := take_pair hm hxy hx hy hl hr
    have hs : Shift M ((x+1) ::ₘ (y-1) ::ₘ W) := ⟨x,y,W,hxy,hw,he,rfl⟩
    obtain ⟨T,ht,hf,hd⟩ := ih _ (step_energy hs) (step_valid hm hs)
    have ho := step_order hs
    exact ⟨T,ht,hf,ho.1.trans hd.1,ho.2.1.trans hd.2.1,
      fun t => (hd.2.2 t).trans (ho.2.2 t)⟩

end
end Rook
