import Packs

/-! Five probability claims suffice, regardless of the size of the price grid. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}
variable {t a b c d e f g h l w : ℕ} {x y z X Y Z : ℝ}

theorem Claim.tangent (h : Claim p R i j y) (hr : 1/4 ≤ R) :
    16*y ≤ 49*span p i j - 12 := by
  apply le_of_mul_le_mul_right _ h.span_pos
  nlinarith only [h.bound,hr,sq_nonneg (7*span p i j - 2)]

theorem Pack.linear (w : Pack p R i t x) (hp : Grid (m+1) p)
    (hi : i ≤ m) (hr : 1/4 ≤ R) : 16*x ≤ 49*(p i + p (i+1)) - 12*t := by
  induction w with
  | nil => simp only [hp.zero,Nat.cast_zero]; linarith [hp.nonneg (by omega : 1 ≤ m+1)]
  | @add i j k t x y w hij hc ih =>
    have hjk := hc.lt
    have h1 := hp.mono hij (by omega)
    have h2 := hp.mono (show i+1 ≤ k by omega) (by omega)
    have hh := hc.tangent hr
    rw [span] at hh
    rw [Nat.cast_add_one]
    linarith only [ih (by omega),hh,h1,h2]

theorem Claim.residual (hr : 0 < R) (h : Claim p R i j y) :
    0 < 1-y := pos_of_mul_pos_left (hr.trans_le h.bound) h.span_pos.le

theorem claim_pair (hr : 0 < R) (h1 : Claim p R i j x) (h2 : Claim p R k l y)
    (hs : span p i j + span p k l ≤ X) : 4*R ≤ (2-x-y)*X := by
  let u := span p i j
  let v := span p k l
  have hu : 0 < u := h1.span_pos
  have hv : 0 < v := h2.span_pos
  have he : u+v ≤ X := hs
  have h : 4*R ≤ (2-x-y)*(u+v) := by
    apply le_of_mul_le_mul_right _ (mul_pos hu hv)
    have hx := mul_le_mul_of_nonneg_right h1.bound
      (show 0 ≤ (u+v)*v by positivity)
    have hy := mul_le_mul_of_nonneg_right h2.bound
      (show 0 ≤ (u+v)*u by positivity)
    change R*((u+v)*v) ≤ (1-x)*u*((u+v)*v) at hx
    change R*((u+v)*u) ≤ (1-y)*v*((u+v)*u) at hy
    linarith only [hx,hy,mul_nonneg hr.le (sq_nonneg (u-v))]
  exact h.trans (mul_le_mul_of_nonneg_left he
    (by linarith [h1.residual hr,h2.residual hr]))

theorem pivot (hp : Grid (m+1) p) (hr : 0 < R) (ht : Short m p R 5)
    (hi : 0 < i) (him : i < m) (ha : 0 < p (i+1)) (hb : 0 < 1-p i) :
    1 ≤ R/p (i+1) + R/(1-p i) := by
  by_contra! hn
  have h1 := div_pos hr ha
  have h2 := div_pos hr hb
  have h3 := (div_lt_one ha).mp (by linarith : R/p (i+1) < 1)
  have h4 := (div_lt_one hb).mp (by linarith : R/(1-p i) < 1)
  have a := claim_of_large hi hr (by simpa [span,hp.zero] using h3 : R < span p 0 i)
  have b := claim_of_large him hr (by simpa [span,hp.one] using h4 : R < span p i m)
  have he := ht le_rfl (by decide : 2 ≤ 5) ((Pack.nil.add le_rfl a).add le_rfl b)
  simp only [span,hp.zero,hp.one,sub_zero] at he
  linarith

theorem six (hp : Grid (m+1) p) (hr : 1/4 ≤ R) (ht : Short m p R 5)
    (h1 : Claim p R a b x) (h2 : Claim p R c d y) (h3 : Claim p R e f z)
    (h4 : Claim p R g h X) (h5 : Claim p R i j Y) (h6 : Claim p R k l Z)
    (hbc : b ≤ c) (hde : d ≤ e) (hfg : f ≤ g) (hhi : h ≤ i) (hjk : j ≤ k) (hl : l ≤ m) :
    x+y+z+X+Y+Z ≤ 1 := by
  have h0 : 0 < R := by linarith
  have hab := h1.lt
  have hcd := h2.lt
  have hef := h3.lt
  have hgh := h4.lt
  have hij := h5.lt
  have hkl := h6.lt
  have h13 := claim_pair h0 h1 h3 (show span p a b + span p e f ≤ p (f+1) by
    unfold span
    linarith only [hp.nonneg (show a ≤ m+1 by omega),
      hp.mono (show b+1 ≤ e by omega) (by omega)])
  have h46 := claim_pair h0 h4 h6 (show span p g h + span p k l ≤ 1-p f by
    unfold span
    linarith only [hp.le_one (show l+1 ≤ m+1 by omega),
      hp.mono (show h+1 ≤ k by omega) (by omega),hp.mono hfg (by omega)])
  have h25 := claim_pair h0 h2 h5 (show span p c d + span p i j ≤ 1 by
    unfold span
    linarith only [hp.nonneg (show c ≤ m+1 by omega),hp.le_one (show j+1 ≤ m+1 by omega),
      hp.mono (show d+1 ≤ i by omega) (by omega)])
  have hp1 : 0 < p (f+1) := pos_of_mul_pos_right (by linarith : 0 < (2-x-z)*p (f+1))
    (by linarith [h1.residual h0,h3.residual h0])
  have hp2 : 0 < 1-p f := pos_of_mul_pos_right (by linarith : 0 < (2-X-Z)*(1-p f))
    (by linarith [h4.residual h0,h6.residual h0])
  have hh := pivot hp h0 ht (by omega) (by omega) hp1 hp2
  rw [← div_le_iff₀ hp1] at h13
  rw [← div_le_iff₀ hp2] at h46
  rw [mul_div_assoc] at h13 h46
  linarith only [hr,h13,h46,h25,hh]

theorem five_suffice (hp : Grid (m+1) p) (hr : 1/4 ≤ R) (ht : Short m p R 5) :
    AllPacks m p R := by
  intro i t x hi w
  rcases lt_trichotomy t 6 with h|h|h
  · exact ht hi (by omega) w
  · subst t
    cases w with
    | add w h56 h6 =>
      cases w with
      | add w h45 h5 =>
        cases w with
        | add w h34 h4 =>
          cases w with
          | add w h23 h3 =>
            cases w with
            | add w h12 h2 =>
              cases w with
              | add w _ h1 =>
                cases w
                rw [zero_add]
                exact six hp hr ht h1 h2 h3 h4 h5 h6 h12 h23 h34 h45 h56 hi
  have hh : (7:ℝ) ≤ t := by exact_mod_cast (show 7 ≤ t by omega)
  linarith only [hh,w.linear hp hi hr,hp.le_one (show i ≤ m+1 by omega),
    hp.le_one (show i+1 ≤ m+1 by omega)]

theorem five_test (hm : 0 < m) (hp : Grid (m+1) p) :
    Reweight m p R ↔ 1/4 ≤ R ∧ Gaps m p R ∧ Short m p R 5 := by
  rw [reweight_iff hm hp]
  exact ⟨fun h => ⟨h.1,h.2.1,fun _ _ _ hi _ w => h.2.2 hi w⟩,
    fun h => ⟨h.1,h.2.1,five_suffice hp h.1 h.2.2⟩⟩

end
end Trade
