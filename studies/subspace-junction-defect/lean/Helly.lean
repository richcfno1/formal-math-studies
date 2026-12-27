import Families


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


variable {ι : Type*}

/-- Each chart decomposes size into four monotone coordinates. -/
def chart (p : Shape) (z : Bool) (i : Fin 4) : ℤ :=
  if i = 0 then p.k else if i = 1 then p.o else
    if i = 2 then (if z then p.b+p.d else p.b) else (if z then p.c else p.c+p.d)

def active (f : Shape) : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < chart f false i)

def hellyNumber (f : Shape) (t : ℤ) : ℕ :=
  min (active f).card (size f - t + 1).toNat

def Feasible (f : Shape) (P : ι → Shape) (s : Finset ι) (t : ℤ) : Prop :=
  ∃ p, Good p ∧ Below p f ∧ t ≤ size p ∧ ∀ i ∈ s, Below p (P i)

theorem chart_sum (p : Shape) (z : Bool) :
    ∑ i, chart p z i = size p := by
  rw [Fin.sum_univ_four]
  cases z <;> simp [chart, size] <;> omega

theorem chart_mono (h : Below p q) (z : Bool) (i : Fin 4) :
    chart p z i ≤ chart q z i := by
  unfold Below at h
  unfold chart
  split_ifs <;> omega

theorem chart_nonneg (h : Good p) (z : Bool) (i : Fin 4) : 0 ≤ chart p z i := by
  unfold Good at h
  unfold chart
  split_ifs <;> omega

theorem chart_flat (h : p.d = 0) (z : Bool) (i : Fin 4) : chart p z i = chart p false i := by
  simp [chart, h]

theorem cut_failure {P : ι → Shape} {t : ℤ} (hn : ¬ Cuts P t) :
    ∃ (z : Bool) (w : Fin 4 → ι), (∑ i, chart (P (w i)) z i) < t := by
  obtain ⟨i, hi⟩ := not_forall.mp hn
  obtain ⟨j, hj⟩ := not_forall.mp hi
  obtain ⟨l, hl⟩ := not_forall.mp hj
  obtain ⟨m, hm⟩ := not_forall.mp hl
  unfold cut at hm
  by_cases h : (P i).k + (P j).o + ((P l).b+(P l).d+(P m).c) < t
  · refine ⟨true, fun n => if n = 0 then i else if n = 1 then j else if n = 2 then l else m, ?_⟩
    simp [Fin.sum_univ_four, chart]
    omega
  · refine ⟨false, fun n => if n = 0 then i else if n = 1 then j else if n = 2 then m else l, ?_⟩
    simp [Fin.sum_univ_four, chart]
    omega

theorem truncate_weights (d : Fin 4 → ℤ) (hd : ∀ i, 0 ≤ d i) (k : ℤ) (hk : 0 ≤ k)
    (h : k < ∑ i, d i) :
    ∃ s : Finset (Fin 4), (∀ i ∈ s, 0 < d i) ∧ s.card ≤ (k+1).toNat ∧ k < ∑ i ∈ s, d i := by
  let a := Finset.univ.filter (fun i => d i ≠ 0)
  have ha (i) (hi : i ∈ a) : 0 < d i := lt_of_le_of_ne (hd i) (Finset.mem_filter.mp hi).2.symm
  by_cases hle : a.card ≤ (k+1).toNat
  · exact ⟨a, ha, hle, by unfold a; rw [Finset.sum_filter_ne_zero]; exact h⟩
  obtain ⟨s, hs, e⟩ := Finset.exists_subset_card_eq (le_of_not_ge hle)
  refine ⟨s, fun i g => ha i (hs g), e.le, ?_⟩
  have h1 : (∑ _i ∈ s, (1 : ℤ)) ≤ ∑ i ∈ s, d i :=
    Finset.sum_le_sum (fun i g => ha i (hs g))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  omega

omit [FiniteDimensional K V] in
/-- Sharp bound on the cardinality of a certificate of non-realizability. -/
theorem small_obstruction (P : ι → Shape) (a : ι) (h : ∀ i, Fits B C (P i))
    {t : ℤ} (ht : t ≤ size (frame B C)) (hn : ¬ Common P t) :
    ∃ s : Finset ι, s.card ≤ hellyNumber (frame B C) t ∧ ¬ Feasible (frame B C) P s t := by
  classical
  let f := frame B C
  obtain ⟨z, w, hw⟩ := cut_failure (mt (common_iff_cuts P a (fun i => (h i).1) t).mpr hn)
  let d (i : Fin 4) := chart f z i - chart (P (w i)) z i
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (chart_mono (h (w i)).2 z i)
  have sumd : size f - t < ∑ i, d i := by
    unfold d
    rw [Finset.sum_sub_distrib, chart_sum]
    omega
  obtain ⟨s, hs, hc, he⟩ := truncate_weights d hd _ (sub_nonneg.mpr ht) sumd
  have hsub : s ⊆ active f := by
    intro i hi
    have h1 := hs i hi
    unfold d at h1
    rw [chart_flat (show f.d = 0 from rfl)] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (chart_nonneg (h (w i)).1 z i) (sub_pos.mp h1)⟩
  refine ⟨s.image w, Finset.card_image_le.trans (le_min (Finset.card_le_card hsub) hc), ?_⟩
  rintro ⟨p, _, hp, hsize, g⟩
  have h1 : ∑ i ∈ s, d i ≤ ∑ i ∈ s, (chart f z i - chart p z i) :=
    Finset.sum_le_sum fun i hi => sub_le_sub_left
      (chart_mono (g (w i) (Finset.mem_image_of_mem w hi)) z i) _
  have h2 : ∑ i ∈ s, (chart f z i - chart p z i) ≤ ∑ i, (chart f z i - chart p z i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sub_nonneg.mpr (chart_mono hp z i)
  have h3 := h1.trans h2
  rw [Finset.sum_sub_distrib (s := Finset.univ), chart_sum, chart_sum] at h3
  exact (not_lt_of_ge (sub_le_sub_left hsize (size f))) (he.trans_le h3)

end Junction
