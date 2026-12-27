import Smoothing

/-! A set of winners competes with an independent blocker mask.
Given their union, the first active label in a random permutation
is uniform on the union. -/

noncomputable section
namespace Tail
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r : ℝ}

def score (H S : Finset I) : ℝ := H.card / ((H ∪ S).card : ℝ)

def response (b : Mask I) (H : Finset I) := avg b (score H)

def reach (h b : Mask I) := avg h (response b)

omit [Fintype I] in
theorem score_ge {i : I} {H : Finset I} (hi : i ∈ H) (S : Finset I) :
    share i S ≤ score H S := by
  have hp : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have h := card_le_card (show H ⊆ H ∪ S from subset_union_left)
  have hu : (0:ℝ) < (H ∪ S).card := lt_of_lt_of_le hp (Nat.cast_le.mpr h)
  have he : (H ∪ S).card ≤ H.card + (S.erase i).card := by
    apply le_trans _ (card_union_le H (S.erase i))
    apply card_le_card
    intro j hj
    rcases mem_union.mp hj with hm|hm
    · exact mem_union_left _ hm
    · by_cases he : j = i
      · exact mem_union_left _ (he.symm ▸ hi)
      · exact mem_union_right _ (mem_erase.mpr ⟨he,hm⟩)
  rw [share,score,div_le_div_iff₀ (by positivity) hu,one_mul]
  apply le_trans (Nat.cast_le.mpr he)
  rw [Nat.cast_add,mul_add,mul_one,add_comm]
  exact add_le_add_left (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast card_pos.mpr ⟨i,hi⟩)) _

omit [Fintype I] in
theorem two_gain {i j : I} {H : Finset I} (hi : i ∈ H) (hh : 2 ≤ H.card) (hj : j ≠ i) :
    (1:ℝ)/6 ≤ score H {j} - share i {j} := by
  have hs : (H ∪ {j}).card ≤ H.card + 1 := by simpa using card_union_le H {j}
  have hu : (0:ℝ) < (H ∪ {j}).card := by
    exact_mod_cast card_pos.mpr ⟨i,mem_union_left _ hi⟩
  have he : share i {j} = 1/2 := by
    simp [share,erase_eq_of_notMem (show i ∉ ({j}:Finset I) by simp [Ne.symm hj])]
    norm_num
  rw [he,le_sub_iff_add_le,score,le_div_iff₀ hu]
  have hs' : ((H ∪ {j}).card : ℝ) ≤ H.card + 1 := by exact_mod_cast hs
  have hh' : (2:ℝ) ≤ H.card := by exact_mod_cast hh
  linarith

theorem named (b : Mask I) {H : Finset I} {i : I} (hi : i ∈ H)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    flat n r + noneP b * (1-b.miss i)/2 ≤ response b H :=
  (smooth b i hn hp hr hr' he).trans (avg_mono b (score_ge hi))

theorem two_response (b : Mask I) {H : Finset I} (hh : 2 ≤ H.card)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    flat n r + noneP b * (1-noneP b)/6 ≤ response b H := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < H.card)
  have h := few_active b (univ.erase i) (F := fun S => score H S - share i S)
    (fun S => sub_nonneg.mpr (score_ge hi S)) (by norm_num : (0:ℝ) ≤ 1/6)
    (fun _ hj => two_gain hi hh (mem_erase.mp hj).1)
  rw [avg_sub] at h
  have hu := union_bound b univ
  rw [← sum_erase_add _ _ (mem_univ i)] at hu
  have hl : 0 ≤ noneP b := (none_bounds b).1
  change 1-noneP b ≤ _ at hu
  unfold response
  linarith only [h,smooth b i hn hp hr hr' he,
    mul_le_mul_of_nonneg_left hu hl,mul_nonneg hl (sub_nonneg.mpr (b.hi i))]

theorem simple_response (b : Mask I) {H : Finset I} (hh : H ≠ ∅)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    flat n r ≤ response b H := by
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hh
  have h := mul_nonneg (none_bounds b).1 (sub_nonneg.mpr (b.hi i))
  linarith [named b hi hn hp hr hr' he]

theorem response_nil (b : Mask I) : response b ∅ = 0 := by simp [response,avg,score]

theorem finite_bound (h b : Mask I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    (1-noneP h) * flat n r ≤ reach h b := by
  rw [← avg_active]
  apply avg_mono
  intro S
  split
  · subst S; rw [response_nil]
  · exact simple_response b ‹_› hn hp hr hr' he


theorem union_response (h m b : Mask I) :
    reach (join h m) b = avg h (fun A => avg m (fun C => response b (A ∪ C))) :=
  (avg_join _ _ _).symm

theorem upper_response (h m b : Mask I) :
    reach h (join m b) = avg h (fun A => avg m (fun C =>
      avg b (fun D => score A (C ∪ D)))) := by
  simp_rw [avg_join]
  rfl

theorem finite_root {x : ℝ} (hx : 0 < x) (hy : x ≤ 1) (hp : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r^n := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one
    (continuousOn_id.pow n) (show x ∈ Set.Icc _ _ from
      ⟨by simpa [hp.ne'] using hx.le,by simpa using hy⟩)
  have h0 : r ≠ 0 := by
    intro hz
    subst r
    change (0:ℝ)^n = x at he
    rw [zero_pow hp.ne'] at he
    exact hx.ne he
  exact ⟨r,lt_of_le_of_ne hr.1 (Ne.symm h0),hr.2,he.symm⟩

theorem kernel_bound (h b : Mask I) (hn : Fintype.card I = n+1) (hp : 0 < n)
    (h0 : 0 < noneP b) (h1 : noneP b < 1) :
    (1-noneP h) * limit (noneP b) ≤ reach h b := by
  obtain ⟨r,hr,hr',he⟩ := finite_root h0 h1.le hp
  have ht : r < 1 := hr'.lt_of_ne (by intro he'; simp [he'] at he; linarith)
  apply le_trans _ (finite_bound h b hn hp hr hr' he)
  rw [he]
  exact mul_le_mul_of_nonneg_left (limit_bounds hp hr ht).1 (sub_nonneg.mpr (none_bounds h).2)

end Tail
