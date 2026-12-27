import Intervals

namespace SpanScale
open Finset
open scoped Classical
variable {X Y : Type} {D : MatrixOn X} {d : MatrixOn Y}

theorem diameter_bound (hd : Law D) {t : ℝ} (hf : Embeds D d t)
    (a b : Y) : ∃ x y, t * d a b ≤ D x y := by
  obtain ⟨F,ht,_,hl⟩ := hf
  obtain ⟨x,y,h⟩ := (directed (ht b)).mp (hl a b)
  unfold scaled at h
  exact ⟨x,y,by linarith [nonnegative hd (ht a).1 x,nonnegative hd (ht b).1 y]⟩

variable [Fintype X] [Nonempty X]

theorem bounded_scale (hd : Law D) {a b : Y} (hp : 0 < d a b) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t, Embeds D d t → t ≤ R := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun v : X × X => D v.1 v.2) univ_nonempty
  refine ⟨D z.1 z.2 / d a b,div_nonneg (positive hd _ _) hp.le,fun t ht => ?_⟩
  obtain ⟨x,y,h⟩ := diameter_bound hd ht a b
  exact (le_div_iff₀ hp).mpr (h.trans (hz (x,y) (mem_univ _)))

variable [Fintype Y] [Nonempty Y]

theorem finite_spectrum (hd : Law D) (hy : Law d) {a b : Y} (hp : 0 < d a b) :
    ∃ B : Finset Form, B.card ≤ Fintype.card (Pin Y → X) ∧
      ∀ t, (0 ≤ t ∧ Embeds D d t) ↔ ∃ b ∈ B, inside b t := by
  classical
  obtain ⟨R,_,hr⟩ := bounded_scale hd hp
  refine ⟨univ.image (component D d R),card_image_le.trans (by rw [card_univ]),fun t => ?_⟩
  simp only [exists_mem_image,mem_univ,true_and,← spectrum_window hd hy]
  exact ⟨fun h => ⟨h.1,hr _ h.2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem zero_scale (hd : Law D) (d : MatrixOn Y) : Embeds D d 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun _ => D x,fun _ => ⟨?_,?_⟩,?_,?_⟩
  · intro a b
    change D a b ≤ D x a + D x b
    rw [hd.symm x a]
    exact hd.tri a x b
  · intro a
    exact ⟨x,by simpa only [hd.diag,add_zero] using hd.symm a x⟩
  · intro a b y
    simp [scaled]
  · intro a b
    exact ⟨x,by simp [scaled]⟩

theorem best_scale (hd : Law D) (hy : Law d) {a b : Y} (hp : 0 < d a b) :
    ∃ t, 0 ≤ t ∧ Embeds D d t ∧ ∀ u, Embeds D d u → u ≤ t := by
  classical
  obtain ⟨B,_,hb⟩ := finite_spectrum hd hy hp
  let S := B.filter fun b => b.1 ≤ b.2
  obtain ⟨z,hz,h1,h2⟩ := (hb 0).mp ⟨le_rfl,zero_scale hd d⟩
  have hmem : z ∈ S := mem_filter.mpr ⟨hz,h1.trans h2⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image S Prod.snd ⟨z,hmem⟩
  obtain ⟨hvh,hvl⟩ := mem_filter.mp hv
  have hw := (hb v.2).mpr ⟨v,hvh,hvl,le_rfl⟩
  refine ⟨_,hw.1,hw.2,fun u hu => ?_⟩
  rcases le_total u 0 with h|h
  · exact h.trans hw.1
  obtain ⟨w,hb,hl,hr⟩ := (hb u).mp ⟨h,hu⟩
  exact hr.trans (hm w (mem_filter.mpr ⟨hb,hl.trans hr⟩))

end SpanScale
