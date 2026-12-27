import RHLocal

/-! # Strict order reversal from roots to permutation hits -/

namespace Rook
open Finset
noncomputable section
variable {n : ℕ} {b c : Board n} {f : ℕ → ℝ}

theorem convex_order (hb : Ferrers b) (hc : Ferrers c)
    (ho : Wider (roots b) (roots c)) (hf : ConvexCost f) :
    score b f ≤ score c f ∧ (score b f = score c f ↔ roots b = roots c ∨ FlatAt c f) ∧
    score c square - score b square =
      ((n-2).factorial:ℝ) * ((energy (roots b):ℝ) - energy (roots c)) := by
  induction b using WellFounded.induction
      (measure fun d : Board n => (energy (roots d)).toNat).wf with
  | h b ih =>
    by_cases he : roots b = roots c
    · simp [same_score hb hc he,he]
    obtain ⟨T,hs,ht⟩ := directed_step (valid_roots hb) (valid_roots hc) ho he
    have ha := step_order hs
    obtain ⟨w,hw,eq⟩ := realization (step_valid (valid_roots hb) hs)
      (ha.1.symm.trans (roots_card b))
    rw [← eq] at hs ht ha
    obtain ⟨hl,hle,hq⟩ := local_comparison hb hw hs hf
    obtain ⟨hu,hue,hq'⟩ := ih w (step_energy hs) hw ht
    refine ⟨hl.trans hu,⟨fun h => ?_,fun h => ?_⟩,by linarith⟩
    · refine Or.inr ?_
      rcases hue.mp (le_antisymm hu (h.ge.trans hl)) with e | ee
      · exact flat_mono hc (show Wider (roots c) (roots w) by
          rw [e]; exact ⟨rfl,rfl,fun _ => le_rfl⟩)
          (hle.mp (le_antisymm hl (hu.trans h.ge)))
      exact ee
    · have hflat := h.resolve_left he
      exact (hle.mpr (flat_mono hw ht hflat)).trans (hue.mpr (.inr hflat))

theorem maximum_exists (hb : Ferrers b) :
    ∃ c : Board n, Ferrers c ∧ area c = area b ∧ Final (roots c) := by
  obtain ⟨T,ht,hf,ho⟩ := terminal (valid_roots hb)
  obtain ⟨c,hc,he⟩ := realization ht (ho.1.symm.trans (roots_card b))
  refine ⟨c,hc,?_,by rwa [he]⟩
  have heq := ho.2.1
  rw [← he,roots_sum,roots_sum] at heq
  omega

theorem final_order (hb : Ferrers b) (hc : Ferrers c) (he : area b = area c)
    (hfin : Final (roots c)) : Wider (roots b) (roots c) := by
  obtain ⟨T,ht,hf,ho⟩ := terminal (valid_roots hb)
  have eq := final_unique ht (valid_roots hc) hf hfin
    (by rw [← ho.1,roots_card,roots_card])
    (by rw [← ho.2.1,roots_sum,roots_sum,he])
  rwa [eq] at ho

theorem interior (hb : Ferrers b) (hc : Ferrers c)
    (ho : Wider (roots b) (roots c)) (hne : roots b ≠ roots c) :
    ∃ j, Reach c j ∧ Reach c (j+2) := by
  obtain ⟨T,hs,ht⟩ := directed_step (valid_roots hb) (valid_roots hc) ho hne
  obtain ⟨w,hw,eq⟩ := realization (step_valid (valid_roots hb) hs)
    ((step_order hs).1.symm.trans (roots_card b))
  rw [← eq] at hs ht
  obtain ⟨x,y,V,hxy,hv,hb',hw'⟩ := hs
  have hn : n = V.card+2 := by simpa [hb'] using (roots_card b).symm
  generalize hz : V.card = m at hn
  subst n
  obtain ⟨W,hW,e⟩ := realization hv hz
  rw [← e] at hb' hw'
  have hi := valid_roots hb
  rw [hb'] at hi
  have hm := inside hi hxy
  have hp := (local_interval hw hW hw' hm.1 hm.2 _).mp ⟨1,rfl⟩
  exact ⟨_,reach_mono hw ht hp.1, reach_mono hw ht hp.2⟩

theorem strict_rigidity (hb : Ferrers b) (hc : Ferrers c) (he : area b = area c)
    (hfin : Final (roots c)) (hf : ∀ j, 0 < second f j) :
    score b f = score c f ↔ Final (roots b) := by
  refine ⟨fun h => ?_, fun h => same_score hb hc
    (final_unique (valid_roots hb) (valid_roots hc) h hfin
      (by rw [roots_card,roots_card]) (by rw [roots_sum,roots_sum,he])) _⟩
  have ho := final_order hb hc he hfin
  by_cases hroot : roots b = roots c
  · rwa [hroot]
  obtain ⟨j,ha,hd⟩ := interior hb hc ho hroot
  have hv : ConvexCost f := fun i => (hf i).le
  have hf' := ((convex_order hb hc ho hv).2.1.mp h).resolve_left hroot
  exact False.elim ((hf _).ne' (hf' j ha hd))

end
end Rook
