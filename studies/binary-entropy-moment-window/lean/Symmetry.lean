import Reflection

/-! The cubic coefficient gives the correct one-sided inequality at a clipped minimum. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {F : Jet (-W.a) W.b} {κ : ℝ}

theorem smooth_high (hs : EvenOn W F.f) (hk : 0 < κ)
    (hn : ∀ y ∈ Icc (-W.a) W.b, F.j y ≤ -24*κ) :
    Apex W F.f (W.b-W.a) := by
  let z := W.b-W.a
  have hz : z ∈ band W := balance_in W
  obtain ⟨ha,hb⟩ := (band_pairs W z).mp hz
  have ho := pq_order W z
  obtain ⟨P,cp,pa,pb,hu⟩ := majorant F hn ⟨ha,ho.le.trans hb⟩ ⟨ha.trans ho.le,hb⟩ ho
  have hu' (x) (hx : x ∈ Icc (-W.a) W.b) : F.f x ≤ P x :=
    (le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _))).trans (hu x hx)
  have hp : twin W (p W z) = q W z := by
    change z-p W z = _
    linarith [pq_add W z]
  have hq : twin W (q W z) = p W z := by
    change z-q W z = _
    linarith [pq_add W z]
  have he := hs (p W z)
  rw [hp] at he
  refine ⟨hz,?_⟩
  intro y hy
  have h := (gauss_slice hy).toFits
  change avg _ _ ≤ avg (gauss W z) _
  calc
    _ ≤ avg (gauss W y) (reflect W P) := by
      apply avg_mono h
      intro x hx
      unfold reflect
      linarith [hu' x hx,hu' _ (twin_in hx),hs x]
    _ = avg (gauss W z) (reflect W P) := reflect_same h (gauss_slice hz).toFits cp
    _ = _ := by
      rw [gauss_value,gauss_value]
      unfold reflect
      rw [hp,hq,pa,pb,he]
      ring

theorem smooth_low (hs : EvenOn W F.f) (hk : 0 < κ)
    (hn : ∀ y ∈ Icc (-W.a) W.b, F.j y ≤ -24*κ) :
    FloorAt W F.f (clipped W) := by
  let z := clipped W
  let t := mid W z
  have hz : z ∈ band W := clipped_in W
  have ht : t ∈ Ioo (-W.a) W.b := mid_in hz
  obtain ⟨P,cp,pa,pt,pb,hl⟩ := minorant F hn ht
  have he := hs (-W.a)
  rw [show twin W (-W.a) = W.b by unfold twin;ring] at he
  have hl' (x) (hx : x ∈ Icc (-W.a) W.b) : P x ≤ F.f x := by
    have h1 := sub_nonneg.mpr hx.1
    have h2 := sub_nonneg.mpr hx.2
    exact (le_add_of_nonneg_right (by positivity)).trans (hl x hx)
  refine ⟨hz,?_⟩
  intro y hy
  have h := (lobatto_slice hy).toFits
  have g := (lobatto_slice hz).toFits
  have c : 2*t = W.b-W.a ∨ (2*t < W.b-W.a ∧ z = left W) ∨
      (W.b-W.a < 2*t ∧ z = right W) := clip_cases W
  change avg (lobatto W z) _ ≤ avg (lobatto W y) _
  rcases c with hc|hc
  · calc
      _ = avg (lobatto W z) (reflect W P) := by
        rw [lobatto_value,lobatto_value]
        unfold reflect
        rw [show twin W (-W.a) = W.b by unfold twin;ring,
          show twin W W.b = -W.a by unfold twin;ring,
          show twin W (mid W z) = t by change W.b-W.a-t = t;linarith,pa,pt,pb,he]
        dsimp [t]
        ring
      _ = avg (lobatto W y) (reflect W P) := reflect_same g h cp
      _ ≤ _ := by
        apply avg_mono h
        intro x hx
        unfold reflect
        linarith [hl' x hx,hl' _ (twin_in hx),hs x]
  obtain ⟨A,B,C,D,hp⟩ := cp
  have rat : B+C*(W.b-W.a)+D*(W.b^2-W.a*W.b+W.a^2)=0 := by
    have hd : 0 < W.a+W.b := add_pos W.pa W.pb
    apply mul_left_cancel₀ hd.ne'
    rw [mul_zero]
    have hg : P W.b = P (-W.a) := pb.trans (he.trans pa.symm)
    rw [hp,hp] at hg
    linear_combination hg
  have diff : P (twin W t) - P t =
      D*(2*t-(W.b-W.a))*((t+W.a)*(W.b-t)) := by
    rw [hp,hp]
    unfold twin
    linear_combination (W.b-W.a-2*t)*rat
  have sign : D*(2*t-(W.b-W.a)) ≤ 0 := by
    have hlt := hl' _ (twin_in (Ioo_subset_Icc_self ht))
    rw [hs,← pt] at hlt
    have pos : 0 < (t+W.a)*(W.b-t) :=
      mul_pos (by linarith [ht.1]) (sub_pos.mpr ht.2)
    exact nonpos_of_mul_nonpos_left (diff ▸ sub_nonpos.mpr hlt) pos
  calc
    _ = avg (lobatto W z) P := by
      rw [lobatto_value,lobatto_value,pa,pb,show P (mid W z) = _ from pt]
    _ ≤ avg (lobatto W y) P := by
      rw [cubic_eval (lobatto_slice hz) _ _ _ _ hp,cubic_eval (lobatto_slice hy) _ _ _ _ hp]
      rcases hc with ⟨hc,rfl'⟩|⟨hc,rfl'⟩
      · have hd := nonneg_of_mul_nonpos_left sign (sub_neg.mpr hc)
        rw [rfl']
        gcongr
        · exact W.pv.le
        · exact hy.1
      have hd := nonpos_of_mul_nonpos_left sign (sub_pos.mpr hc)
      rw [rfl']
      exact add_le_add_right (mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left hy.2 W.pv.le) hd) _
    _ ≤ _ := avg_mono h hl'
end Moment
