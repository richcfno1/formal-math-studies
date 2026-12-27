import Tracking

noncomputable section
namespace Memory
variable {ι : Type*}

open Clock

def feasible (R : Bank ι) (p : ι → ℝ) (x : ℝ) (l u : ι → ℝ) (a b B : ℝ) (cs : List Slot)
    (w : List ℝ) : Prop :=
  Legal x cs w ∧ (∀ z ∈ w, z ∈ Set.Icc a b) ∧ travel x w ≤ B ∧
    l ≤ R.run p w ∧ R.run p w ≤ u

namespace Bank
variable {R : Bank ι}
namespace Tube
variable (T : R.Tube) {p q : ι → ℝ} {i j : ι} {x y : ℝ}

open Clock

/-- One fixed prescription works for any calendar, amplitude window and travel
allowance for which a feasible control exists. -/
theorem universal {w v : List ℝ} (hp : R.regular p) (hx : R.seated x p) (hw : T.Program p w)
    {a b B : ℝ} (hx' : x ∈ Set.Icc a b) {cs : List Slot} (hv : feasible R p x T.l T.u a b B cs v) :
    feasible R p x T.l T.u a b B cs (drive x w cs) ∧
      R.run p (drive x w cs) = R.run p w ∧ travel x (drive x w cs) ≤ travel x v := by
  obtain ⟨hl,hm,hb,hv⟩ := hv
  have ht := T.compulsory hw hp hx hv
  have hc := necessary ht hl
  obtain ⟨he,hd⟩ := tracks hc hx
  have h : travel x (drive x w cs) ≤ travel x v := hd.le.trans (Toll.length.optimal ht)
  exact ⟨⟨legal,script hc hx' (ht.confined hx' hm),h.trans hb,he.symm ▸ T.writes hw⟩,he,h⟩

theorem test {w : List ℝ} (hp : R.regular p) (hx : R.seated x p) (hw : T.Program p w)
    {a b B : ℝ} (hx' : x ∈ Set.Icc a b) {cs : List Slot} :
    (∃ v, feasible R p x T.l T.u a b B cs v) ↔
      pending x w cs = [] ∧ (∀ z ∈ w, z ∈ Set.Icc a b) ∧ travel x w ≤ B := by
  constructor
  · rintro ⟨v,hl,hm,hb,hv⟩
    have ht := T.compulsory hw hp hx hv
    exact ⟨deadline.mp (necessary ht hl),ht.confined hx' hm,(Toll.length.optimal ht).trans hb⟩
  · rintro ⟨hc,hm,hb⟩
    have hh := deadline.mpr hc
    obtain ⟨he,hd⟩ := tracks hh hx
    exact ⟨drive x w cs,legal,script hh hx' hm,hd.le.trans hb,he.symm ▸ T.writes hw⟩

end Tube

open Clock

theorem feasible_iff [Fintype ι] {p l u : ι → ℝ} {x a b B : ℝ} (hp : R.regular p)
    (hx : R.seated x p) (hx' : x ∈ Set.Icc a b) (cs : List Slot) :
    (∃ v, feasible R p x l u a b B cs v) ↔
      ∃ (h : R.consistent l u) (w : List ℝ), (R.tighten h).Program p w ∧
        w.length ≤ Fintype.card ι ∧ pending x w cs = [] ∧
        (∀ z ∈ w, z ∈ Set.Icc a b) ∧ travel x w ≤ B := by
  have he (h : R.consistent l u) (v : List ℝ) :
      feasible R p x l u a b B cs v ↔
        feasible R p x (R.tighten h).l (R.tighten h).u a b B cs v := by
    unfold feasible
    rw [R.tighten_iff h (R.run_regular hp _)]
  constructor
  · rintro ⟨v,hv⟩
    have h := R.necessity (R.run_regular hp _) hv.2.2.2.1 hv.2.2.2.2
    obtain ⟨w,hw,hn⟩ := (R.tighten h).produce hp
    exact ⟨h,w,hw,hn,((R.tighten h).test hp hx hw hx').mp ⟨v,(he h v).mp hv⟩⟩
  · rintro ⟨h,w,hw,_,hc⟩
    obtain ⟨v,hv⟩ := ((R.tighten h).test hp hx hw hx' (cs := cs) (B := B)).mpr hc
    exact ⟨v,(he h v).mpr hv⟩

end Bank
end Memory
