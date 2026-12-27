import Evaluation

/-! Amplifying the error by the two branches of the MV doubling map. -/

noncomputable section
namespace MVRepair
open Set Filter

variable {I : Type*} {f : Rule I} {U : Ultrafilter I} {d c : ℝ}

def Excess (f : Rule I) (U : Ultrafilter I) (c : ℝ) : Prop :=
  ∀ x, Good x → value U x < 1/2 → f x ≤ 1/2 + c

theorem cap_excess (h : Approx f d) (hd : d < 1/2) (hu : Tracks f U) :
    Excess f U d := by
  intro x hx ht
  let A := {i | 1/2 ≤ x i}
  have ha : Aᶜ ∈ U := by
    have he := (value_spec U hx).2.eventually (eventually_lt_nhds ht)
    exact (show Aᶜ ∈ (U : Filter I) from he.mono (fun _ hi => not_le.mpr hi))
  have hm := (hu Aᶜ).mp ha
  rw [complement h] at hm
  have hg := good_flip hx
  let y := plusV (flipV x) (flipV x)
  have hy : Good y := good_plus hg hg
  have hs : ∀ i ∉ A, flipV y i = 0 := by
    intro i hi
    change ¬1/2 ≤ x i at hi
    unfold y flipV plusV
    rw [min_eq_left (by linarith : 1 ≤ 1 - x i + (1 - x i))]
    ring
  have hb := absorbed h (good_flip hy) (by linarith : f (mark A)+d < 1) hs
  rw [h.2.2.2.1 _ hy] at hb
  have hk := (abs_le.mp (h.2.2.2.2 _ _ hg hg)).2
  rw [h.2.2.2.1 _ hx] at hk
  unfold y at hb
  linarith only [hk,hb,min_le_right (1:ℝ) (1 - f x + (1 - f x))]

theorem propagate (h : Approx f d) (hc : 0 ≤ c) (he : Excess f U c)
    {b : ℝ} (hb : ∀ x, Good x → f x - value U x ≤ b) (x : Vote I) (hx : Good x) :
    f x - value U x ≤ (b + (d+2*c))/2 := by
  by_cases ht : value U x < 1/2
  · have hu := hb _ (good_plus hx hx)
    rw [eval_plus U hx hx,min_eq_right (by linarith : value U x+value U x ≤ 1)] at hu
    have hk := (abs_le.mp (h.2.2.2.2 _ _ hx hx)).1
    have hm := he x hx ht
    rcases le_total 1 (f x + f x) with hle|hle
    · rw [min_eq_left hle] at hk
      linarith
    rw [min_eq_right hle] at hk
    linarith
  · have hg := good_flip hx
    have hv := hb _ (good_flip (good_plus hg hg))
    rw [eval_flip U (good_plus hg hg),h.2.2.2.1 _ (good_plus hg hg),eval_plus U hg hg,
      eval_flip U hx,min_eq_right (by linarith : 1-value U x+(1-value U x) ≤ 1)] at hv
    have hk := (abs_le.mp (h.2.2.2.2 _ _ hg hg)).2
    rw [h.2.2.2.1 _ hx] at hk
    linarith only [hk,hv,hc,min_le_right (1:ℝ) (1-f x+(1-f x))]

theorem repair_bound (h : Approx f d) (hc : 0 ≤ c) (he : Excess f U c) :
    Close f (value U) (d+2*c) := by
  let B := {b : ℝ | ∃ x, Good x ∧ b = f x - value U x}
  have hb : BddAbove B := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    linarith only [(h.2.2.1 x hx).2,(value_spec U hx).1.1]
  have hn : B.Nonempty := ⟨_,_,good_mark ∅,rfl⟩
  have hg (x : Vote I) (hx : Good x) : f x - value U x ≤ sSup B :=
    le_csSup hb ⟨x,hx,rfl⟩
  have hp : sSup B ≤ (sSup B + (d+2*c))/2 := by
    apply csSup_le hn
    rintro _ ⟨x,hx,rfl⟩
    exact propagate h hc he hg _ hx
  intro x hx
  have hv := hg _ (good_flip hx)
  rw [h.2.2.2.1 _ hx,eval_flip U hx] at hv
  exact abs_le.mpr ⟨by linarith,by linarith [hg x hx]⟩

theorem uniform_repair (h : Approx f d) (hd : d < 1/2) (hu : Tracks f U) :
    Close f (value U) (3*d) := by
  rw [show 3*d = d+2*d by ring]
  exact repair_bound h h.1 (cap_excess h hd hu)

theorem exact_representation (h : Approx f 0) :
    ∃! U, ∀ x, Good x → f x = value U x := by
  obtain ⟨U,hu⟩ := subcritical h (binary_split h) le_rfl (by norm_num)
  have ht := uniform_repair h (by norm_num) hu
  refine ⟨U,fun x hx => ?_,?_⟩
  · simpa [sub_eq_zero] using ht x hx
  intro V hv
  exact track_unique (f := f) (U := V)
    (fun A => by rw [hv _ (good_mark A)]; exact eval_tracks V A) hu

end MVRepair
