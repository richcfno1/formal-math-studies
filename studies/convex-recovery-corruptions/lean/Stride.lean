import Cuts

/-! Equal error budgets. A stride condition encodes every admissible
pattern of erasures and replacements, including coincident sensors. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {r : ℝ}

structure Grid (m : ℕ) (x : ℕ → ℝ) : Prop where
  sites : Sites (range m) x
  mono : ∀ ⦃i j⦄, i ≤ j → j < m → x i ≤ x j

structure Layout (m h : ℕ) (x : ℕ → ℝ) (R : ℝ) : Prop where
  first : x (h-1) ≤ R
  last : 1-x (m-h) ≤ R
  step : ∀ i, i+h < m → x (i+h)-x i ≤ 4*R

theorem select_site (hd : #d < h) (hi : i+h ≤ m) :
    ∃ j ∈ range m \ d, i ≤ j ∧ j < i+h := by
  by_contra! hno
  have hh : Ico i (i+h) ⊆ d := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    by_contra hb
    exact h2.not_ge (hno j (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hb⟩) h1)
  have h1 := card_le_card hh
  rw [Nat.card_Ico] at h1
  omega

theorem Robust.layout (hx : Grid m x) (hm : h ≤ m) (hh : 0 < h)
    (hc : Robust (range m) x (fun _ => r) (h-1) (r+R)) : Layout m h x R := by
  constructor
  · have h0 := hc (range (h-1)) (by simp)
    obtain ⟨i,hi,ha⟩ := (h0.boundary (fun j hj => hx.sites j (mem_sdiff.mp hj).1)).1
    simp only [mem_sdiff,mem_range,not_lt] at hi
    linarith [hx.mono hi.2 hi.1]
  · have h0 := hc (Ico (m-h+1) m) (by rw [Nat.card_Ico]; omega)
    obtain ⟨i,hi,ha⟩ := (h0.boundary (fun j hj => hx.sites j (mem_sdiff.mp hj).1)).2
    simp only [mem_sdiff,mem_range,mem_Ico] at hi
    linarith [hx.mono (show i ≤ m-h by omega) (show m-h < m by omega)]
  intro i hi
  have h0 := hc (Ico (i+1) (i+h)) (by rw [Nat.card_Ico]; omega)
  let t := (x i+x (i+h))/2
  have ha := hx.sites i (mem_range.mpr (by omega))
  have hb := hx.sites (i+h) (mem_range.mpr hi)
  have ht : UnitI t := by
    dsimp [t,UnitI]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  obtain ⟨j,hj,hw⟩ := h0 t ht (1/2) ⟨by norm_num,by norm_num⟩
  simp only [mem_sdiff,mem_range,mem_Ico] at hj
  dsimp [risk,t] at hw
  rcases le_or_gt j i with hj'|hj'
  · linarith [hx.mono hj' (show i < m by omega),neg_le_abs (x j-(x i+x (i+h))/2)]
  linarith [hx.mono (show i+h ≤ j by omega) hj.1, le_abs_self (x j-(x i+x (i+h))/2)]

theorem Layout.robust (hx : Grid m x) (hm : h ≤ m) (hh : 0 < h)
    (hl : Layout m h x R) : Robust (range m) x (fun _ => r) (h-1) (r+R) := by
  intro d hd t ht a ha
  have hd' : #d < h := by omega
  by_contra! hb
  obtain ⟨b,hb',_,hb''⟩ := select_site hd' (show 0+h ≤ m by omega)
  obtain ⟨c,hc',hc'',_⟩ := select_site hd' (show m-h+h ≤ m by omega)
  have hfirst := hx.mono (show b ≤ h-1 by omega) (show h-1 < m by omega)
  have hlast := hx.mono hc'' (mem_range.mp (mem_sdiff.mp hc').1)
  have hb1 : x b ≤ t := by
    by_contra! h
    have hh1 := hb b hb'
    rw [risk_right h.le] at hh1
    nlinarith [hl.first,ht.1,ha.1]
  have hc1 : t < x c := by
    by_contra! h
    have hh1 := hb c hc'
    rw [risk_left h] at hh1
    nlinarith [hl.last,ht.2,ha.2]
  let l := (range m \ d).filter fun i => x i ≤ t
  obtain ⟨i,hi,hlast'⟩ := exists_max_image l id ⟨b,mem_filter.mpr ⟨hb',hb1⟩⟩
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  have hic : i < c := lt_of_not_ge fun h =>
    hc1.not_ge ((hx.mono h (mem_range.mp (mem_sdiff.mp hi').1)).trans hi'')
  have hleft := hb _ hi'
  rw [risk_left hi''] at hleft
  have step (j : ℕ) (hj : j ∈ range m \ d) (hij : i < j) (hu : x j-x i ≤ 4*R) :
      False := by
    have hxt : t < x j := lt_of_not_ge fun he =>
      hij.not_ge (hlast' _ (mem_filter.mpr ⟨hj,he⟩))
    have hright := hb _ hj
    rw [risk_right hxt.le] at hright
    have hpos : 0 ≤ x j - x i := sub_nonneg.mpr (hi''.trans hxt.le)
    have h1 : 0 < a := ha.1.lt_of_ne fun e => by
      rw [← e] at hleft
      linarith [hl.first,(hx.sites (h-1) (mem_range.mpr (by omega))).1]
    linarith [mul_le_mul_of_nonneg_right hleft.le (sub_nonneg.mpr ha.2),
      mul_lt_mul_of_pos_right hright h1, mul_nonneg (sq_nonneg (a-1/2)) hpos]
  by_cases hih : i+h < m
  · obtain ⟨j,hj,hij,hj'⟩ := select_site hd' (show i+1+h ≤ m by omega)
    exact step j hj hij (by linarith [hx.mono (show j ≤ i+h by omega) hih,hl.step i hih])
  have hx1 := hx.sites c (mem_sdiff.mp hc').1
  have hn := hx.mono (show m-h ≤ i by omega) (mem_range.mp (mem_sdiff.mp hi').1)
  exact step c hc' hic (by linarith [hx1.2,hl.last,hl.first,
    (hx.sites (h-1) (mem_range.mpr (by omega))).1])

theorem stride (hx : Grid m x) (hm : u+v+v+1 ≤ m) (hr : 0 ≤ r) :
    Recover (range m) x (fun _ => r) u v (r+R) ↔ Layout m (u+v+v+1) x R := by
  rw [recovery hx.sites (fun _ _ => hr)]
  simpa only [Nat.add_sub_cancel] using
    (show Robust (range m) x (fun _ => r) (u+v+v+1-1) (r+R) ↔
      Layout m (u+v+v+1) x R from
      ⟨Robust.layout hx hm (by omega),Layout.robust hx hm (by omega)⟩)

end
end Recovery
