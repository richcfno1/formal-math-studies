import Identification

/-! A one-dimensional sensitivity analysis in the defier fraction.
The modulus is uniform in the outcome scale and the loss rule. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


variable {o : Data n} {d : Rule n} {w : Law n} {f g a b z r : ℝ}

theorem slope_bounds (i j : Bool) : -1 ≤ slope i j ∧ slope i j ≤ 1 := by
  cases i <;> cases j <;> simp [slope,pick]

theorem shift_estimate (i j : Bool) {x y : ℝ} (h : |x-y| ≤ r) :
    x * slope i j ≤ y * slope i j + r := by
  have hs := mul_le_mul_of_nonneg_right (slope_bounds i j).2 (show 0 ≤ |x-y| from abs_nonneg _)
  rcases le_total y x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hs h; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    linarith [mul_le_mul_of_nonneg_right (slope_bounds i j).1 (sub_nonneg.mpr he)]

theorem frontier_estimate {x y X Y : ℝ} (hx : |X-x| ≤ r) (hy : |Y-y| ≤ r) :
    frontier o d X Y ≤ frontier o d x y + 2*r := by
  have h := contrasts_iff.mpr (le_refl (frontier o d x y))
  apply contrasts_iff.mp
  rintro ⟨a,b⟩
  have he := h (a,b)
  simp only [contrasts] at he ⊢
  linarith [shift_estimate a.1 b.1 hx,shift_estimate a.2 b.2 hy]

theorem move_mass {x X E P : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X)
    (he : 0 ≤ P-f-x) (hE : P-f-x ≤ E) (hl : P-(X+E) ≤ g) (hh : g ≤ P) :
    ∃ y, 0 ≤ y ∧ y ≤ X ∧ 0 ≤ P-g-y ∧ P-g-y ≤ E ∧ |y-x| ≤ |g-f| := by
  have h₁ := le_abs_self (g-f)
  have h₂ := neg_le_abs (g-f)
  rcases le_total (x+f-g) 0 with ha|ha
  · exact ⟨0,le_rfl,h0.trans hx,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases le_total (x+f-g) X with hb|hb
  · exact ⟨_,ha,hb,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨X,h0.trans hx,le_rfl,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem fixed_attain (ho : Valid o) (hd : ValidRule d) (hl : floorF o ≤ f) (hh : f ≤ ceilF o) :
    ∃ w, Fits (restrict o f f) w ∧ share w = f ∧ cost d w = fixed o d f := by
  have hc : compatible (restrict o f f) :=
    (max_le le_rfl hl).trans (le_min le_rfl hh)
  have hv := ho.rewindow f f
  obtain ⟨w,h,he⟩ := attain_lower hv ((compatibility_iff hv).mp hc) hd
  exact ⟨w,h,le_antisymm h.hi h.lo,he⟩

theorem fixed_compare (ho : Valid o) (hd : ValidRule d) (hl : floorF o ≤ f) (hh : f ≤ ceilF o)
    (gl : floorF o ≤ g) (gh : g ≤ ceilF o) :
    fixed o d g ≤ fixed o d f + 2*|g-f| := by
  obtain ⟨w,hw,hf,he⟩ := fixed_attain ho hd hl hh
  let x := pre (row w.N) (edge n d)
  let y := post (col w.A) (d 0)
  have hc : Cell (restrict o f f) d f x y := by
    have c := hw.cell d
    unfold share at hf
    rw [hf] at c
    exact c
  have h₁ : total o.r - (o.X d + o.E d) ≤ g := by
    rw [Data.X,Data.E,post]
    linarith [(max_le_iff.mp gl).1]
  have h₂ : total o.s - (o.Y d + o.G d) ≤ g := by
    rw [Data.Y,Data.G,post]
    linarith [(max_le_iff.mp gl).2]
  obtain ⟨X,h0,hX,he',hE,hx⟩ := move_mass hc.x0 hc.xX hc.e0 hc.eE h₁ (le_min_iff.mp gh).1
  obtain ⟨Y,k0,hY,hg',hG,hy⟩ := move_mass hc.y0 hc.yY hc.g0 hc.gG h₂ (le_min_iff.mp gh).2
  have hc' : Cell (restrict o g g) d g X Y := ⟨le_rfl,le_rfl,h0,hX,k0,hY,he',hE,hg',hG⟩
  obtain ⟨v,hv,_,_,_,hv'⟩ := hc'.lift (ho.rewindow g g) hd
  have hm : frontier o d x y ≤ fixed o d f := (hw.lower (ho.rewindow f f) hd).trans_eq he
  have hn : fixed o d g ≤ frontier o d X Y :=
    (hv.bounds (ho.rewindow g g) hd).1.trans_eq hv'
  exact hn.trans ((frontier_estimate hx hy).trans (add_le_add hm le_rfl))

theorem fixed_lipschitz (ho : Valid o) (hd : ValidRule d) (hl : floorF o ≤ f) (hh : f ≤ ceilF o)
    (gl : floorF o ≤ g) (gh : g ≤ ceilF o) :
    |fixed o d g - fixed o d f| ≤ 2*|g-f| := by
  have h := fixed_compare ho hd gl gh hl hh
  rw [abs_sub_comm f] at h
  exact abs_le.mpr ⟨by linarith,by linarith [fixed_compare ho hd hl hh gl gh]⟩

theorem fixed_convex (ho : Valid o) (hd : ValidRule d) (hl : floorF o ≤ f) (hh : f ≤ ceilF o)
    (gl : floorF o ≤ g) (gh : g ≤ ceilF o) (ha : 0 ≤ a) (hb : a ≤ 1) :
    fixed o d (blend a f g) ≤ blend a (fixed o d f) (fixed o d g) := by
  obtain ⟨w,hw,hf,he⟩ := fixed_attain ho hd hl hh
  obtain ⟨v,hv,hg,hi⟩ := fixed_attain ho hd gl gh
  have h := mix_fits (hw.rewindow (hl.trans_eq hf.symm) (hf.trans_le hh))
    (hv.rewindow (gl.trans_eq hg.symm) (hg.trans_le gh)) ha hb
  have hs := mix_share a w v
  rw [hf,hg] at hs
  have hm := ((h.rewindow hs.ge hs.le).bounds (ho.rewindow _ _) hd).1
  rw [mix_cost,he,hi] at hm
  exact hm

def clip (l h t : ℝ) := max l (min h t)

theorem clip_between {l h t u : ℝ} (hl : l ≤ u) (hh : u ≤ h) :
    l ≤ clip l h t ∧ clip l h t ≤ h ∧
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ blend a t u = clip l h t := by
  refine ⟨le_max_left _ _,max_le (hl.trans hh) (min_le_left _ _),?_⟩
  rcases le_total t u with he|he
  · exact blend_exists (le_max_of_le_right (le_min (he.trans hh) le_rfl))
      (max_le hl ((min_le_right _ _).trans he))
  obtain ⟨a,ha,hb,he'⟩ := blend_exists (le_max_of_le_right (le_min hh he) :
    u ≤ clip l h t) (max_le (hl.trans he) (min_le_right _ _))
  exact ⟨1-a,by linarith,by linarith,by unfold blend at *; unfold clip; linarith⟩

/-- A single unrestricted optimal defier share determines the minimizing
share for every compatible sensitivity interval. -/
theorem phase (ho : Valid o) (hd : ValidRule d)
    (hc : floorF o ≤ ceilF o) :
    ∃ t, floorF o ≤ t ∧ t ≤ ceilF o ∧ ∀ l h, compatible (restrict o l h) →
      lower (restrict o l h) d = fixed o d (clip l h t) := by
  let O := restrict o (floorF o) (ceilF o)
  have hv : Valid O := ho.rewindow _ _
  have hO : compatible O := by
    change max (floorF o) (floorF o) ≤ min (ceilF o) (ceilF o)
    simpa using hc
  obtain ⟨w,hw,he⟩ := attain_lower hv ((compatibility_iff hv).mp hO) hd
  refine ⟨share w,hw.lo,hw.hi,?_⟩
  intro l h hh
  have hh' := ho.rewindow l h
  obtain ⟨v,hv',hvz⟩ := attain_lower hh' ((compatibility_iff hh').mp hh) hd
  have hvO : Fits O v := hv'.rewindow hv'.range.1 hv'.range.2
  have hz := he.trans_le (hvO.bounds hv hd).1
  obtain ⟨hl,hu,a,ha,hb,hs⟩ := clip_between (t := share w) (l := l) (h := h)
    (u := share v) hv'.lo hv'.hi
  have hm := mix_fits hw hvO ha hb
  rw [← mix_share] at hs
  have hm' : Fits (restrict o (clip l h (share w)) (clip l h (share w))) (mix a w v) :=
    hm.rewindow hs.ge hs.le
  have hcost := (hm'.bounds (ho.rewindow _ _) hd).1
  rw [mix_cost] at hcost
  refine le_antisymm ?_ ((hcost.trans (blend_le ha hb hz le_rfl)).trans_eq hvz)
  obtain ⟨u,hu',hus,hue⟩ := fixed_attain ho hd
    (hm.range.1.trans_eq hs) (hs.symm.trans_le hm.range.2)
  have hu'' := hu'.rewindow (hl.trans_eq hus.symm) (hus.trans_le hu)
  exact (hu''.bounds hh' hd).1.trans_eq hue

end IV
