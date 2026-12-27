import Interpolation

/-! Compatibility uses only totals of the two overlap margins.
Both endpoints and every intervening probability are achieved. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


def floorF (o : Data n) := max (total o.r - total o.u) (total o.s - total o.v)

def ceilF (o : Data n) := min (total o.r) (total o.s)

def compatible (o : Data n) := max o.lo (floorF o) ≤ min o.hi (ceilF o)

def fixed (o : Data n) (d : Rule n) (f : ℝ) := lower (restrict o f f) d

variable {o : Data n} {d : Rule n} {w : Law n} {f g a b z : ℝ}

/-- Truncated signed gain threshold. Loss occurs for Y1 - Y0 < delta. -/
def gain (n : ℕ) (delta : ℤ) : Rule n :=
  fun i => min (i.val + delta).toNat (n+1)

theorem gain_valid (n : ℕ) (delta : ℤ) : ValidRule (gain n delta) := by
  refine ⟨fun i j h => ?_, fun _ => min_le_right _ _⟩
  have he := Fin.le_iff_val_le_val.mp h
  unfold gain; omega

theorem gain_event (delta : ℤ) (i j : Level n) :
    j.val < gain n delta i ↔ (j.val : ℤ) - i.val < delta := by
  unfold gain; omega

theorem Fits.range (hw : Fits o w) : floorF o ≤ share w ∧ share w ≤ ceilF o := by
  have hn : share w = total o.r - total (row w.N) := by rw [share,hw.fr,total_sub]
  have ha : share w = total o.s - total (col w.A) := by rw [share,total_row,hw.fs,total_sub]
  exact ⟨max_le (by linarith [total_comp hw.N.le]) (by linarith [total_comp hw.A.le]),
    le_min (by linarith [total_nn hw.N.nn]) (by linarith [total_nn hw.A.nn])⟩

theorem share_iff (ho : Valid o) :
    (∃ w, Fits o w ∧ share w = f) ↔
    max o.lo (floorF o) ≤ f ∧ f ≤ min o.hi (ceilF o) := by
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨max_le h.lo h.range.1,le_min h.hi h.range.2⟩
  · simp only [floorF,ceilF,max_le_iff,le_min_iff]
    rintro ⟨⟨hl,hr,hs⟩,hh,hu,hv⟩
    let j : Rule n := fun _ => 0
    have hj : ValidRule j := ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
    have he : edge n j = n+1 := by
      have h := (edge_spec hj (Fin.last n)).mpr (Nat.succ_pos n)
      rw [Fin.val_last] at h
      exact le_antisymm (edge_le _) h
    have hc : Cell o j f (total o.r-f) (total o.s-f) := by
      refine ⟨hl,hh,sub_nonneg.mpr hu,?_,sub_nonneg.mpr hv,?_,?_,?_,?_,?_⟩
      · rw [Data.X,he,pre_full]; linarith
      · change _ ≤ post o.v 0; rw [post,pre_zero]; linarith
      · linarith
      · rw [sub_self]; exact post_nn ho.u _
      · linarith
      · rw [sub_self]; exact pre_nn ho.v _
    obtain ⟨w,hw,hf,_⟩ := hc.lift ho hj
    exact ⟨w,hw,hf⟩

theorem compatibility_iff (ho : Valid o) : compatible o ↔ ∃ w, Fits o w := by
  constructor
  · intro hc
    obtain ⟨w,h,_⟩ := (share_iff ho).mpr ⟨le_rfl,hc⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    exact (max_le h.lo h.range.1).trans (le_min h.hi h.range.2)

/-- The full identified set with invalid windows represented by the empty set. -/
theorem identified (ho : Valid o) (hd : ValidRule d) :
    (∃ w, Fits o w ∧ cost d w = z) ↔ compatible o ∧ lower o d ≤ z ∧ z ≤ upper o d := by
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨(compatibility_iff ho).mpr ⟨w,h⟩,h.bounds ho hd⟩
  · rintro ⟨hc,hl,hh⟩
    have hf := (compatibility_iff ho).mp hc
    obtain ⟨w,hw,he⟩ := attain_lower ho hf hd
    obtain ⟨v,hv,hg⟩ := attain_upper ho hf hd
    obtain ⟨a,ha,hb,hm⟩ := blend_exists hl hh
    exact ⟨_,mix_fits hw hv ha hb,by rw [mix_cost,he,hg,hm]⟩

theorem fixed_iff (ho : Valid o) (hd : ValidRule d) :
    (∃ w, Fits o w ∧ share w = f ∧ cost d w = z) ↔
    (max o.lo (floorF o) ≤ f ∧ f ≤ min o.hi (ceilF o)) ∧
    fixed o d f ≤ z ∧ z ≤ upper (restrict o f f) d := by
  have h := identified (z := z) (ho.rewindow f f) hd
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    have hw' : Fits (restrict o o.lo o.hi) w := hw
    exact ⟨(share_iff ho).mp ⟨_,hw,rfl⟩,
      (h.mp ⟨w,hw'.rewindow le_rfl le_rfl,rfl⟩).2⟩
  · rintro ⟨hf,hz⟩
    obtain ⟨v,hv,hvf⟩ := (share_iff ho).mpr hf
    have hv' : Fits (restrict o o.lo o.hi) v := hv
    have hc := (compatibility_iff (ho.rewindow f f)).mpr
      ⟨v,hv'.rewindow hvf.ge hvf.le⟩
    obtain ⟨w,hw,he⟩ := h.mpr ⟨hc,hz⟩
    have hf' : share w = f := le_antisymm hw.hi hw.lo
    exact ⟨w,hw.rewindow (((le_max_left _ _).trans hf.1).trans_eq hf'.symm)
      (hf'.trans_le (hf.2.trans (min_le_left _ _))),hf',he⟩

end IV
