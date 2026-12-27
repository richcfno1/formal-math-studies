import Contest

/-! Two nested cuts in the same first-acceptable-item experiment.
A middle-band winner can compete with the highest band or share a
label with it. Either possibility forces slack. -/

noncomputable section
namespace Tail
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r s a d c : ℝ}

def loss (b : Mask I) (l : ℝ) (A : Finset I) :=
  response b A - (if A = ∅ then 0 else l)

theorem mean_loss (h b : Mask I) (l : ℝ) :
    avg h (loss b l) = reach h b - (1-noneP h) * l := by
  unfold loss
  rw [avg_sub,avg_active,reach]

theorem loss_nn (b : Mask I) (A : Finset I) (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    0 ≤ loss b (flat n r) A := by
  unfold loss
  split
  · subst A; simp [response_nil]
  · exact sub_nonneg.mpr (simple_response b ‹_› hn hp hr hr' he)

theorem hit_label (m : Mask I) (i : I) :
    avg m (fun C => if i ∈ C then 1 else 0) = 1-m.miss i := by
  have he (C : Finset I) : (if i ∈ C then (1:ℝ) else 0) =
      ∏ j, if j ∈ C then 1 else (if i = j then 0 else 1) := by
    have hh (j : I) : (if j ∈ C then (1:ℝ) else (if i = j then 0 else 1)) =
        if i = j then (if i ∈ C then 1 else 0) else 1 := by
      by_cases h : i = j
      · subst j; simp
      · simp [h]
    simp_rw [hh]
    simp
  simp_rw [he]
  rw [factor]
  have hh (j : I) : (1-m.miss j)*1 + m.miss j * (if i=j then 0 else 1) =
      if i=j then 1-m.miss j else 1 := by split <;> ring
  simp_rw [hh,Fintype.prod_ite_eq]

theorem coupled_node (m b : Mask I) (A : Finset I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n)
    (hs : 0 < s) (hs' : s ≤ 1) (hf : noneP (join m b) = s^n)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hc₁ : c ≤ a * noneP b * (1-noneP b)/6) (hc₂ : c ≤ d * noneP (join m b)/2) :
    (if A = ∅ then 0 else (1-noneP m) * c) ≤
      a * avg m (fun C => loss b (flat n r) (A ∪ C)) + d * loss (join m b) (flat n s) A := by
  split
  · apply add_nonneg
    · apply mul_nonneg ha
      rw [← avg_const m 0]
      exact avg_mono m (fun _ => loss_nn b _ hn hp hr hr' he)
    · exact mul_nonneg hd (loss_nn _ _ hn hp hs hs' hf)
  · rename_i hA
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hA
    have top : (1-m.miss i) * c ≤ d * loss (join m b) (flat n s) A := by
      rw [loss,ite_eq_right hA]
      have hj : 1-m.miss i ≤ 1-(join m b).miss i :=
        sub_le_sub_left (mul_le_of_le_one_right (m.lo i) (b.hi i)) _
      calc
        _ ≤ (1-(join m b).miss i) * (d * noneP (join m b)/2) :=
          mul_le_mul hj hc₂ hc (sub_nonneg.mpr ((join m b).hi i))
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_left (named (join m b) hi hn hp hs hs' hf) hd]
    have low : (1-noneP m) * c ≤
        a * avg m (fun C => loss b (flat n r) (A ∪ C)) + (1-m.miss i) * c := by
      rw [← avg_active,← avg_mul,← hit_label, mul_comm _ c, ← avg_mul, ← avg_add]
      apply avg_mono
      intro C
      have hn' := mul_nonneg ha (loss_nn b (A ∪ C) hn hp hr hr' he)
      by_cases hC : C = ∅
      · simpa [hC] using hn'
      by_cases hi' : i ∈ C
      · simpa [hC,hi'] using add_le_add_left hn' c
      obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp hC
      have hij : i ≠ j := by intro eq; subst j; contradiction
      have hk : 2 ≤ (A ∪ C).card := by
        have hsub : ({i,j} : Finset I) ⊆ A ∪ C := by
          intro k hk
          rcases mem_insert.mp hk with h|h
          · exact mem_union_left _ (h.symm ▸ hi)
          · exact mem_union_right _ ((mem_singleton.mp h).symm ▸ hj)
        simpa [hij] using card_le_card hsub
      have hn'' : A ∪ C ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨i,mem_union_left _ hi⟩
      simp only [hC,hi',loss,hn'',ite_false,mul_zero,add_zero]
      linarith only [hc₁,mul_le_mul_of_nonneg_left (two_response b hk hn hp hr hr' he) ha]
    exact low.trans (add_le_add_right top _)

theorem coupled (h m b : Mask I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n)
    (hs : 0 < s) (hs' : s ≤ 1) (hf : noneP (join m b) = s^n)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hc₁ : c ≤ a * noneP b * (1-noneP b)/6) (hc₂ : c ≤ d * noneP (join m b)/2) :
    a * ((1-noneP (join h m)) * flat n r) + d * ((1-noneP h) * flat n s) +
      (1-noneP h)*((1-noneP m)*c) ≤
    a * reach (join h m) b + d * reach h (join m b) := by
  have H := avg_mono h fun A => coupled_node m b A hn hp hr hr' he hs hs' hf ha hd hc hc₁ hc₂
  rw [avg_active,avg_add,avg_mul,avg_mul,avg_join,mean_loss,mean_loss] at H
  linarith only [H]


def surcharge (a d B M : ℝ) := min (a*B*(1-B)/6) (d*(M*B)/2)

theorem coupled_limit (h m b : Mask I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hb : 0 < noneP b) (hb' : noneP b < 1) (hm : 0 < noneP m)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * ((1-noneP (join h m)) * limit (noneP b)) +
    d * ((1-noneP h) * limit (noneP (join m b))) +
    (1-noneP h)*((1-noneP m)*surcharge a d (noneP b) (noneP m)) ≤
    a * reach (join h m) b + d * reach h (join m b) := by
  have hj : 0 < noneP (join m b) := by rw [none_join];exact mul_pos hm hb
  have hj' : noneP (join m b) < 1 := by
    rw [none_join]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hb.le (none_bounds m).2) hb'
  obtain ⟨r,hr,hr',he⟩ := finite_root hb hb'.le hp
  obtain ⟨s,hs,hs',hf⟩ := finite_root hj hj'.le hp
  have ht : r < 1 := hr'.lt_of_ne (by intro eq; simp [eq] at he; linarith)
  have hu : s < 1 := hs'.lt_of_ne (by intro eq; simp [eq] at hf; linarith)
  have hc : 0 ≤ surcharge a d (noneP b) (noneP m) := by
    unfold surcharge
    exact le_min (by have := sub_pos.mpr hb'; positivity) (by positivity)
  apply le_trans _ (coupled h m b hn hp hr hr' he hs hs' hf ha hd hc (min_le_left _ _)
    (by rw [none_join]; exact min_le_right _ _))
  apply add_le_add_left
  apply add_le_add
  · rw [he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (limit_bounds hp hr ht).1 (sub_nonneg.mpr (none_bounds _).2)) ha
  · rw [hf]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (limit_bounds hp hs hu).1 (sub_nonneg.mpr (none_bounds _).2)) hd

theorem strict_gap (h m b : Mask I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hb : 0 < noneP b) (hb' : noneP b < 1) (hm : 0 < noneP m)
    (hm' : noneP m < 1) (hh' : noneP h < 1) (ha : 0 < a) (hd : 0 < d) :
    a * ((1-noneP (join h m)) * limit (noneP b)) +
    d * ((1-noneP h) * limit (noneP (join m b))) <
    a * reach (join h m) b + d * reach h (join m b) := by
  apply lt_of_lt_of_le _ (coupled_limit h m b hn hp hb hb' hm ha.le hd.le)
  apply lt_add_of_pos_right
  have hc := sub_pos.mpr hb'
  exact mul_pos (sub_pos.mpr hh') (mul_pos (sub_pos.mpr hm') (lt_min
    (by positivity) (by positivity)))

end Tail
