import Layers

/-! Positive relative odds strictly below one force a chain of optimal placements. -/
noncomputable section
namespace Drift
open Finset

abbrev Code (K N : ℕ) := Fin (K+2) → Fin (N+1)

variable {K N M : ℕ} {x y : Plan} (D : Field)

def readCode (c : Code K N) (i : ℕ) : ℕ :=
  if h : i < K+2 then (c ⟨i,h⟩).val else 0

def encode (hx : Layout K N x) : Code K N :=
  fun i => ⟨x i, Nat.lt_succ_of_le (layout_bound hx (by omega))⟩

theorem encoded (hx : Layout K N x) {i : ℕ} (hi : i ≤ K+1) :
    readCode (encode hx) i = x i := by
  simp only [readCode,encode,dite_eq_left (show i < K+2 by omega)]

theorem encoded_layout (hx : Layout K N x) : Layout K N (readCode (encode hx)) := by
  refine ⟨(encoded hx (by omega)).trans hx.1,(encoded hx le_rfl).trans hx.2.1,?_⟩
  intro i j hi hj
  rw [encoded hx (by omega),encoded hx hj]
  exact hx.2.2 i j hi hj

theorem encoded_total (hx : Layout K N x) :
    total D (readCode (encode hx)) K = total D x K := by
  apply blend_congr D (Nat.lt_succ_self K)
  intro i j hi hj
  simp only [lengthAt,encoded hx hj,encoded hx (by omega : i ≤ K+1)]

def optima (K N : ℕ) : Finset (Code K N) := by
  classical
  exact univ.filter fun c => Best D K N (readCode c)

theorem mem_optima {c : Code K N} : c ∈ optima D K N ↔ Best D K N (readCode c) := by
  classical
  simp [optima]

theorem existence (h : K < N) : (optima D K N).Nonempty := by
  classical
  let base (i : ℕ) := if i = K+1 then N else i
  have hb : Layout K N base := by
    refine ⟨by simp [base],by simp [base],?_⟩
    intro i j hi hj
    unfold base
    split <;> split <;> omega
  let s := (univ : Finset (Code K N)).filter fun c => Layout K N (readCode c)
  have hs : s.Nonempty := ⟨encode hb, mem_filter.mpr ⟨mem_univ _,encoded_layout hb⟩⟩
  obtain ⟨c,hc,hm⟩ := exists_min_image s (fun c => total D (readCode c) K) hs
  have hx := (mem_filter.mp hc).2
  refine ⟨c,(mem_optima D).mpr ⟨hx,?_⟩⟩
  intro y hy
  rw [representation _ hx,representation _ hy,← encoded_total D hy]
  exact hm _ (mem_filter.mpr ⟨mem_univ _,encoded_layout hy⟩)

theorem best_total (hx : Best D K N x) (hy : Layout K N y) :
    total D x K ≤ total D y K := by
  simpa only [representation _ hx.1,representation _ hy] using hx.2 y hy

theorem rigid_spans (hs : Strict D) (hx : Best D K N x) (hy : Best D K N y)
    {i j : ℕ} (hi : i < j) (hj : j ≤ K+1) :
    dist (lengthAt x i j) (lengthAt y i j) ≤ 1 := by
  have h0 : loss D K N x y ≤ 0 := (stability D hx hy.1).trans
    (sub_nonpos.mpr (hy.2 _ hx.1))
  exact loss_rigid D hs (le_antisymm h0 (loss_nonneg _ _ _ _ _)) hi hj

theorem rigid_point (hs : Strict D) (hx : Best D K N x) (hy : Best D K N y)
    {i : ℕ} (hi : i ≤ K+1) : dist (x i) (y i) ≤ 1 := by
  by_cases he : i = 0
  · simp [he,hx.1.1,hy.1.1,dist]
  simpa [lengthAt,hx.1.1,hy.1.1] using rigid_spans _ hs hx hy (by omega : 0 < i) hi

theorem chain (hs : Strict D) (hx : Best D K N x) (hy : Best D K N y) :
    Unit K x y ∨ Unit K y x := by
  by_cases h : ∃ i ≤ K+1, y i < x i
  · right
    obtain ⟨i,hi,hh⟩ := h
    intro j hj
    have h0 := rigid_point D hs hx hy hj
    unfold dist at h0
    rcases lt_trichotomy i j with h|rfl|h
    · have ht := rigid_spans _ hs hx hy h hj
      have := hx.1.2.2 i j h hj
      have := hy.1.2.2 i j h hj
      unfold dist lengthAt at ht
      omega
    · omega
    · have ht := rigid_spans _ hs hx hy h hi
      have := hx.1.2.2 j i h hi
      have := hy.1.2.2 j i h hi
      unfold dist lengthAt at ht
      omega
  · left
    push Not at h
    intro i hi
    have ht := rigid_point _ hs hx hy hi
    have := h i hi
    unfold dist at ht
    omega

def weight (K : ℕ) (x : Plan) := ∑ i ∈ range K, x (i+1)

theorem weight_range (h : Unit K x y) :
    weight K x ≤ weight K y ∧ weight K y ≤ weight K x + K := by
  constructor
  · apply sum_le_sum
    intro i hi
    have := h (i+1) (by have := mem_range.mp hi;omega)
    omega
  · apply le_trans (b := ∑ i ∈ range K, (x (i+1)+1))
    · apply sum_le_sum
      intro i hi
      have := h (i+1) (by have := mem_range.mp hi;omega)
      omega
    · simp [weight,sum_add_distrib]

theorem weight_strict {c d : Code K N} (hx : Layout K N (readCode c))
    (hy : Layout K N (readCode d)) (hu : Unit K (readCode c) (readCode d)) (hd : c ≠ d) :
    weight K (readCode c) < weight K (readCode d) := by
  have he : ∃ i < K, readCode c (i+1) ≠ readCode d (i+1) := by
    by_contra! h
    apply hd
    funext i
    apply Fin.ext
    have hh : readCode c i = readCode d i := by
      by_cases hi : i.val = 0
      · rw [hi,hx.1,hy.1]
      by_cases hj : i.val = K+1
      · rw [hj,hx.2.1,hy.2.1]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using h (i.val-1) (by omega)
    simpa [readCode] using hh
  obtain ⟨i,hi,he⟩ := he
  unfold weight
  apply sum_lt_sum
  · intro j hj
    have := hu (j+1) (by have := mem_range.mp hj; omega)
    omega
  · have := hu (i+1) (by omega)
    exact ⟨i,mem_range.mpr hi,by omega⟩

theorem count_optima (hs : Strict D) (K N : ℕ) : (optima D K N).card ≤ K+1 := by
  rcases (optima D K N).eq_empty_or_nonempty with he|hh
  · simp [he]
  let w (c : Code K N) := weight K (readCode c)
  obtain ⟨a,ha,hm⟩ := exists_min_image _ w hh
  let f (c : Code K N) := w c - w a
  rw [← card_range (K+1)]
  apply card_le_card_of_injOn f
  · intro c hc
    have hh := chain D hs ((mem_optima _).mp ha) ((mem_optima _).mp hc)
    apply mem_range.mpr
    change weight K (readCode c) - weight K (readCode a) < K+1
    rcases hh with h|h <;> have := weight_range h <;> omega
  · intro c hc d hd he
    have h₁ := hm c hc
    have h₂ := hm d hd
    unfold f at he
    have he' : weight K (readCode c) = weight K (readCode d) := show w c = w d by omega
    have h₃ := (mem_optima D).mp hc
    have h₄ := (mem_optima D).mp hd
    by_contra hn
    rcases chain D hs h₃ h₄ with h|h
    · exact he'.not_lt (weight_strict h₃.1 h₄.1 h hn)
    · exact he'.symm.not_lt (weight_strict h₄.1 h₃.1 h (Ne.symm hn))

end Drift
