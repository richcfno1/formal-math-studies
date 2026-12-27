import Doubling

/-! A three-copy test improves the repair modulus through the critical range. -/

noncomputable section
namespace MVRepair

def carry {I : Type*} (x : Vote I) : Vote I :=
  flipV (plusV (flipV x) (flipV (plusV x x)))

variable {I : Type*} {x : Vote I} {f : Rule I} {U : Ultrafilter I} {d b : ℝ}

theorem good_carry (hx : Good x) : Good (carry x) :=
  good_flip (good_plus (good_flip hx) (good_flip (good_plus hx hx)))

theorem carry_score (h : Approx f d) (hx : Good x) (hf : 1/2 < f x) :
    f x - 2*d ≤ f (carry x) := by
  have hh := good_plus hx hx
  have hz := (abs_le.mp (h.2.2.2.2 _ _ hx hx)).1
  rw [min_eq_left (by linarith : 1 ≤ f x + f x)] at hz
  have ht := (abs_le.mp (h.2.2.2.2 _ _ (good_flip hx) (good_flip hh))).2
  rw [h.2.2.2.1 _ hx,h.2.2.2.1 _ hh] at ht
  rw [carry,h.2.2.2.1 _ (good_plus (good_flip hx) (good_flip hh))]
  linarith only [hz,ht,min_le_right (1:ℝ) (1-f x+(1-f (plusV x x)))]

theorem before_third (h : Approx f d) (hd : d < 1/4) (hu : Tracks f U) (hx : Good x)
    (ht : value U x < 1/3) : f (carry x) ≤ d := by
  let A := {i | 1/3 ≤ x i}
  have ha : Aᶜ ∈ U := by
    have he := (value_spec U hx).2.eventually (eventually_lt_nhds ht)
    exact (show Aᶜ ∈ (U : Filter I) from he.mono (fun _ hi => not_le.mpr hi))
  have hm := (hu Aᶜ).mp ha
  rw [complement h] at hm
  apply absorbed h (good_carry hx) (by linarith : f (mark A)+d < 1)
  intro i hi
  change ¬1/3 ≤ x i at hi
  simp only [carry,flipV,plusV]
  rw [min_eq_right (by linarith : x i+x i ≤ 1),
    min_eq_left (by linarith : 1 ≤ 1-x i+(1-(x i+x i)))]
  ring

theorem cross_quarter (h : Approx f d) (hd : d < 1/4) (hu : Tracks f U)
    (hx : Good x) (hf : 1/2 < f x) : 1/4 ≤ value U x := by
  by_contra! ht
  have hk := (abs_le.mp (h.2.2.2.2 _ _ hx hx)).1
  rw [min_eq_left (by linarith : 1 ≤ f x + f x)] at hk
  have hh : value U (plusV x x) < 1/2 := by
    rw [eval_plus U hx hx]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  linarith [cap_excess h (by linarith) hu _ (good_plus hx hx) hh]

theorem two_step (h : Approx f d) (hd : d < 1/4) (hu : Tracks f U)
    (hb : ∀ x, Good x → f x - value U x ≤ b) (hk : 2*d ≤ b)
    (hx : Good x) : f x - value U x ≤ (b+2*d)/2 := by
  by_cases ht : value U x < 1/2
  · by_cases hf : 1/2 < f x
    · have hl := carry_score h hx hf
      rcases lt_or_ge (value U x) (1/3) with hm|hm
      · linarith [before_third h hd hu hx hm,cross_quarter h hd hu hx hf]
      have hh := hb _ (good_carry hx)
      rw [carry,eval_flip U (good_plus (good_flip hx) (good_flip (good_plus hx hx))),
        eval_plus U (good_flip hx) (good_flip (good_plus hx hx)),
        eval_flip U hx,eval_flip U (good_plus hx hx),eval_plus U hx hx,
        min_eq_right (by linarith : value U x+value U x ≤ 1),
        min_eq_right (by linarith :
          1-value U x+(1-(value U x+value U x)) ≤ 1)] at hh
      unfold carry at hl
      linarith [cap_excess h (by linarith) hu x hx ht]
    have hh := hb _ (good_plus hx hx)
    rw [eval_plus U hx hx,min_eq_right (by linarith : value U x+value U x ≤ 1)] at hh
    have hl := (abs_le.mp (h.2.2.2.2 _ _ hx hx)).1
    rw [min_eq_right (by linarith : f x+f x ≤ 1)] at hl
    linarith [h.1]
  have hg := good_flip hx
  have hv := hb _ (good_flip (good_plus hg hg))
  rw [eval_flip U (good_plus hg hg),h.2.2.2.1 _ (good_plus hg hg),eval_plus U hg hg,
    eval_flip U hx,min_eq_right (by linarith : 1-value U x+(1-value U x) ≤ 1)] at hv
  have hl := (abs_le.mp (h.2.2.2.2 _ _ hg hg)).2
  rw [h.2.2.2.1 _ hx] at hl
  linarith only [hl,hv,h.1,min_le_right (1:ℝ) (1-f x+(1-f x))]

theorem doubled_repair (h : Approx f d) (hd : d < 1/4) (hu : Tracks f U) :
    Close f (value U) (2*d) := by
  let B := {b : ℝ | ∃ x, Good x ∧ b = f x - value U x}
  have hb : BddAbove B := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    linarith only [(h.2.2.1 x hx).2,(value_spec U hx).1.1]
  have hn : B.Nonempty := ⟨_,_,good_mark ∅,rfl⟩
  have hg (x : Vote I) (hx : Good x) : f x - value U x ≤ sSup B :=
    le_csSup hb ⟨x,hx,rfl⟩
  have hp : sSup B ≤ 2*d := by
    by_contra! he
    have ht : sSup B ≤ (sSup B+2*d)/2 := by
      apply csSup_le hn
      rintro _ ⟨x,hx,rfl⟩
      exact two_step h hd hu hg he.le hx
    linarith
  intro x hx
  have hv := hg _ (good_flip hx)
  rw [h.2.2.2.1 _ hx,eval_flip U hx] at hv
  exact abs_le.mpr ⟨by linarith,(hg x hx).trans hp⟩

end MVRepair
