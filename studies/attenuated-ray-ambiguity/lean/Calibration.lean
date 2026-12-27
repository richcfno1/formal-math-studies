import Faults

namespace RayMask

def Corrects (N : ℕ) (S : Mask) (p : Plan) (L : List Probe) (e f : ℕ) :=
  ∀ F G, On S F → On S G → Agree N p F G → Confusable L F G e f f → F = G

variable {N e f : ℕ} {S : Mask} {p : Plan} {A : Scenarios} {L : List Probe}

theorem dim_zero (U : Space) [FiniteDimensional ℚ U] :
    Module.finrank ℚ U = 0 ↔ ∀ F ∈ U, F = 0 := by
  rw [Submodule.finrank_eq_zero]
  constructor
  · rintro rfl F h
    exact h
  · intro h
    exact le_bot_iff.mp (fun F hF => h F hF)

theorem necessary_probes (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hc : Corrects N S p L e f) : (core S p.flatten).card ≤ L.length-(e+2*f) := by
  let J := L.drop (e+f+f)
  have hz : Module.finrank ℚ (residual (ghosts S p.flatten) J) = 0 := by
    apply (dim_zero _).mpr
    intro F he
    obtain ⟨hg,hz⟩ := residual_iff.mp he
    have hf := ((ghosts_iff hp ht hs).mp hg).1
    have h₀ : On S 0 := by simp [On]
    apply hc F 0 hf h₀
    · rwa [same_data hp ht hs hf h₀,sub_zero]
    · exact suffix_collision L fun P h => (hz _ h).trans (map_zero _).symm
  have hu := rank_floor S p.flatten J
  rw [hz,show J.length = L.length-(e+f+f) from List.length_drop] at hu
  omega

theorem sharp_probes (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hl : Full S A L) (ha : p.flatten ∈ A) :
    Corrects N S p L e f ↔ (core S p.flatten).card ≤ L.length-(e+2*f) := by
  refine ⟨necessary_probes hp ht hs,?_⟩
  intro hm F G hf hg he hc
  obtain ⟨J,hj,hn,hq⟩ := thin hc
  have hr := hl _ ha J hj
  have hd : Module.finrank ℚ (residual (ghosts S p.flatten) J) = 0 := by omega
  apply sub_eq_zero.mp
  apply (dim_zero _).mp hd
  rw [residual_iff]
  exact ⟨(same_data hp ht hs hf hg).mp he,fun P h => by rw [map_sub,hq _ h,sub_self]⟩

/-- All possible surviving packet sets are known in advance. Their
realization is disclosed after the probes are fixed. -/
theorem design (S : Mask) (N : ℕ) (H : List Plan) (ht : Within S N)
    (hh : ∀ p ∈ H, Good p ∧ ConvexFor S p.flatten) (m e f : ℕ) :
    (∃ L : List Probe, L.length = m ∧ (∀ P ∈ L, BoundedMask S (H.length * 2^(m-1)) P) ∧
      ∀ p ∈ H, Corrects N S p L e f) ↔
      ∀ p ∈ H, (core S p.flatten).card ≤ m-(e+2*f) := by
  constructor
  · rintro ⟨L,rfl,_,hc⟩ p h
    exact necessary_probes (hh p h).1 ht (hh p h).2 (hc p h)
  · intro hx
    obtain ⟨L,he,hl,hb⟩ := universal S (H.map List.flatten) m
    rw [List.length_map] at hb
    refine ⟨L,he,hb,?_⟩
    intro p h
    apply (sharp_probes (hh p h).1 ht (hh p h).2 hl (List.mem_map_of_mem h)).mpr
    rw [he]
    exact hx p h

end RayMask
