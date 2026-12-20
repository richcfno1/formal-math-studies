import HeightCore

open Finset
namespace OddGrids

variable {w h r s : ℤ} {R B S : Finset Point}

theorem rising_count (hr : 0 ≤ r) (hw : r < w) (hh : r < h)
    (hR : ∀ c ⊆ R, Increasing c → (c.card:ℤ) ≤ r)
    (hg : ∀ a ∈ S, a ∈ grid w h ∧ rises R w r a) :
    (S.card:ℤ) ≤ r*(w+h-1-r+1) := by
  refine rank_count S (fun a => paddedRank R w r a.1 a.2) (fun a => a.1-a.2+h-1)
    hr (by omega) ?_ ?_
  · intro a ha
    obtain ⟨ha',hp⟩ := hg a ha
    have hc := padded_coords R hw.le ha'
    have := box.mp ha'
    exact ⟨hc.1,rise_cap hp ha' hR,by omega,by omega⟩
  · intro a ha b hb
    exact rise_label_injective (hg a ha).2 (hg b hb).2

theorem flat_count (hs : 0 ≤ s) (hw : r+s < w) (hh : r+s < h)
    (hr : 0 ≤ r) (hB : ∀ c ⊆ B, Decreasing c → (c.card:ℤ) ≤ s)
    (hg : ∀ a ∈ S, a ∈ grid w h ∧ a ∈ B ∧ ¬rises R w r a) :
    (S.card:ℤ) ≤ s*(w+h-1-r-s+1) := by
  refine rank_count S (decRank B h) (blueLabel R w r) hs (by omega) ?_ ?_
  · intro a ha
    obtain ⟨ha',hb,hp⟩ := hg a ha
    have hc := padded_coords R (show r ≤ w by omega) ha'
    have hd := dec_coords B ha'
    have hu := dec_cap hb ha' hB
    have := box.mp ha'
    exact ⟨hd.1,hu,by unfold blueLabel;omega,flat_label hp (by omega) (by omega) (by omega)⟩
  · intro a ha b hb he hl
    obtain ⟨ha',haB,hpa⟩ := hg a ha
    obtain ⟨hb',hbB,hpb⟩ := hg b hb
    by_contra hne
    have h₁ : ¬(a.1<b.1 ∧ b.2<a.2) := by
      rintro ⟨hx,hy⟩
      exact he.not_lt (dec_order haB ha' hx hy)
    have h₂ : ¬(b.1<a.1 ∧ a.2<b.2) := by
      rintro ⟨hx,hy⟩
      exact he.symm.not_lt (dec_order hbB hb' hx hy)
    rcases (by omega : (a.1≤b.1 ∧ a.2≤b.2) ∨ (b.1≤a.1 ∧ b.2≤a.2)) with h|h
    · exact hl.not_lt (flat_order hpa h.1 h.2 hne)
    · exact hl.symm.not_lt (flat_order hpb h.1 h.2 (Ne.symm hne))

theorem rankBound : RankBound := by
  classical
  intro w h r s R B hr hs hw hh cover hR hB
  let P := (grid w h).filter (rises R w r)
  let Q := (grid w h).filter (fun a => ¬rises R w r a)
  have hp : (P.card:ℤ) ≤ r*(w+h-1-r+1) :=
    rising_count hr (by omega) (by omega) hR (fun _ ha => mem_filter.mp ha)
  have hq : (Q.card:ℤ) ≤ s*(w+h-1-r-s+1) := by
    apply flat_count (R:=R) hs hw hh hr hB
    intro a ha
    obtain ⟨hg,hn⟩ := mem_filter.mp ha
    refine ⟨hg,?_,hn⟩
    exact (mem_union.mp (cover hg)).resolve_left (fun hm => hn (red_rises hm hg r))
  have ht : P.card+Q.card=(grid w h).card := card_filter_add_card_filter_not ..
  have he : (P.card:ℤ)+(Q.card:ℤ)=w*h := by
    rw [← Nat.cast_add,ht,area (by omega) (by omega)]
  linarith

end OddGrids
