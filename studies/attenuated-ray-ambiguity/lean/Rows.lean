import Pixels
import Mathlib.Data.List.Sublists

namespace RayMask

abbrev Probe := Grid →ₗ[ℚ] ℚ
abbrev Space := Submodule ℚ Grid

def BoundedMask (S : Mask) (M : ℕ) (P : Probe) :=
  ∃ c : Point → ℕ, (∀ a ∈ S, c a ≤ M) ∧ P = ∑ a ∈ S, (c a : ℚ) • pixel a

def Detects (U : Space) (P : Probe) := ∃ F ∈ U, P F ≠ 0

variable {S : Mask} {b : ℕ} {P : Probe} {F : Grid}

/-- One excluded integer per condition, regardless of coefficient size. -/
theorem avoid (f g : Grid → ℚ) (W : List Grid) :
    ∃ t : ℕ, t ≤ W.length ∧ ∀ x ∈ W, g x ≠ 0 → f x + (t:ℚ) * g x ≠ 0 := by
  classical
  let bad := W.toFinset.image fun x => -f x / g x
  let pool := (Finset.range (W.length+1)).image (fun t : ℕ => (t:ℚ))
  have hc : bad.card < pool.card := by
    have ha : bad.card ≤ W.length := Finset.card_image_le.trans (List.toFinset_card_le _)
    have hb : pool.card = W.length+1 := by
      unfold pool
      rw [Finset.card_image_of_injective _ Nat.cast_injective,
        Finset.card_range]
    omega
  obtain ⟨t,ht,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨m,Nat.le_of_lt_succ (Finset.mem_range.mp hm),?_⟩
  intro x hx hg he
  apply hb
  exact Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,
    (div_eq_iff hg).mpr (by linarith)⟩

theorem one_mask (S : Mask) (W : List Grid) :
    ∃ P, BoundedMask S W.length P ∧
      ∀ x ∈ W, (∃ a ∈ S, pixel a x ≠ 0) → P x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,⟨fun _ => 0,by simp,by simp⟩,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨P,⟨c,hc,he⟩,hp⟩ := ih
    obtain ⟨t,ht,hx⟩ := avoid P (pixel a) W
    refine ⟨P+(t:ℚ) • pixel a,⟨fun u => if u = a then t else c u,?_,?_⟩,?_⟩
    · intro u hu
      dsimp only
      split
      · exact ht
      · exact hc u ((Finset.mem_insert.mp hu).resolve_left (by assumption))
    · dsimp only
      rw [Finset.sum_insert ha,ite_eq_left (Eq.refl a),add_comm,he]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [ite_eq_right (show u ≠ a from fun h => ha (h ▸ hu))]
    · rintro x hw ⟨u,hu,hv⟩
      change P x + (t:ℚ)*pixel a x ≠ 0
      by_cases hz : pixel a x = 0
      · rw [hz,mul_zero,add_zero]
        exact hp x hw ⟨u,(Finset.mem_insert.mp hu).resolve_left (by rintro rfl; contradiction),hv⟩
      · exact hx x hw hz

theorem witness_row (S : Mask) (L : List Space) (hs : ∀ U ∈ L, ∀ F ∈ U, On S F) :
    ∃ P, BoundedMask S L.length P ∧ ∀ U ∈ L, U ≠ ⊥ → Detects U P := by
  classical
  have sel (U : Space) : ∃ F : Grid, U ≠ ⊥ → F ∈ U ∧ F ≠ 0 := by
    by_cases hz : U = ⊥
    · exact ⟨0,fun hn => (hn hz).elim⟩
    by_contra! h
    apply hz
    apply le_bot_iff.mp
    intro x hx
    change x = 0
    exact (h x).2 hx
  choose f hf using sel
  obtain ⟨P,hp,ht⟩ := one_mask S (L.map f)
  rw [List.length_map] at hp
  refine ⟨P,hp,?_⟩
  intro U hu hn
  obtain ⟨hx,hz⟩ := hf U hn
  refine ⟨_,hx,ht _ (List.mem_map_of_mem hu) ?_⟩
  by_contra he
  apply hz
  funext n y
  by_contra h
  exact he ⟨(n,y),hs U hu _ hx n y h,h⟩

end RayMask
