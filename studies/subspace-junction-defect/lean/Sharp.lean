import Helly
import Mathlib.Tactic.FinCases


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


def flat (x : Fin 4 → ℤ) : Shape := ⟨x 0, x 1, x 2, x 3, 0⟩

theorem flat_chart (x : Fin 4 → ℤ) (i : Fin 4) :
    chart (flat x) false i = x i := by
  fin_cases i <;> simp [flat, chart]

theorem flat_sum (x : Fin 4 → ℤ) : size (flat x) = ∑ i, x i := by
  rw [← chart_sum _ false]
  simp only [flat_chart]

theorem flat_good {x : Fin 4 → ℤ} (hx : ∀ i, 0 ≤ x i) : Good (flat x) :=
  ⟨hx _, hx _, hx _, hx _, le_rfl⟩

theorem flat_le {x : Fin 4 → ℤ} {f : Shape} (hf : f.d = 0)
    (h : ∀ i, x i ≤ chart f false i) : Below (flat x) f := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [Below, flat, chart, hf] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3, h2, h3⟩

theorem fill (x : Fin 4 → ℤ) (hx : ∀ i, 0 ≤ x i) {m : ℤ} (hm : 0 ≤ m)
    (hb : m ≤ ∑ i, x i) : ∃ y : Fin 4 → ℤ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧ ∑ i, y i = m := by
  let a := min (x 0) m
  let b := min (x 1) (m-a)
  let c := min (x 2) (m-a-b)
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else m-a-b-c, ?_, ?_⟩
  · intro i
    have := hx 0
    have := hx 1
    have := hx 2
    have := hx 3
    rw [Fin.sum_univ_four] at hb
    fin_cases i <;> simp [a, b, c] <;> omega
  · simp [Fin.sum_univ_four]

theorem active_nonempty {f : Shape} (h : 0 < size f) : (active f).Nonempty := by
  by_contra hn
  have h0 (i : Fin 4) : chart f false i ≤ 0 := by
    by_contra! hp
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩
  have he := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h0 i)
  rw [chart_sum] at he
  exact h.not_ge he

theorem baseline {f : Shape} (hf : Good f) {t : ℤ} (ht : 1 ≤ t) (hu : t ≤ size f)
    {s : Finset (Fin 4)} (hs : s ⊆ active f) (he : s.card = hellyNumber f t) :
    ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i ∧ x i + (if i ∈ s then 1 else 0) ≤ chart f false i)
      ∧ ∑ i, x i = t-1 := by
  let cap (i : Fin 4) := chart f false i - (if i ∈ s then 1 else 0)
  have hg (i) : 0 ≤ cap i := by
    unfold cap
    split
    next h => exact sub_nonneg.mpr (Finset.mem_filter.mp (hs h)).2
    next => simpa using chart_nonneg hf false i
  have h1 : (∑ i, cap i) = size f - s.card := by
    unfold cap
    rw [Finset.sum_sub_distrib, chart_sum, Finset.sum_boole]
    simp
  unfold hellyNumber at he
  obtain ⟨x, hx, hh⟩ := fill cap hg (m := t-1) (by omega) (by omega)
  exact ⟨x, fun i => ⟨(hx i).1, le_sub_iff_add_le.mp (hx i).2⟩, hh⟩

/-- Sharpness in each actual frame and at each nontrivial threshold.
The obstructing family has zero diagonal at every member. -/
theorem sharp_helly (B C : Submodule K V) {t : ℤ} (ht : 1 ≤ t) (hu : t ≤ size (frame B C)) :
    ∃ (s : Finset (Fin 4)) (P : Fin 4 → Shape),
      s.card = hellyNumber (frame B C) t ∧
      (∀ i, Fits B C (P i) ∧ (P i).d = 0) ∧ ¬ Feasible (frame B C) P s t ∧
      ∀ u, u ⊂ s → Feasible (frame B C) P u t := by
  let f := frame B C
  obtain ⟨s, hs, he⟩ := Finset.exists_subset_card_eq
    (show hellyNumber f t ≤ (active f).card from min_le_left ..)
  have hne : s.Nonempty := by
    have := Finset.card_pos.mpr (active_nonempty (f := f) (by unfold f; omega))
    rw [← Finset.card_pos, he, hellyNumber]
    unfold f at *
    omega
  have hf : Good f := by unfold f; rw [← profile_top]; exact profile_good _ _ _
  obtain ⟨x, hx, hsum⟩ := baseline hf ht hu hs he
  unfold f at hx
  let y (i j : Fin 4) := x j + if j ∈ s ∧ j ≠ i then 1 else 0
  let P (i : Fin 4) := flat (y i)
  refine ⟨s, P, he, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨flat_good ?_, flat_le rfl ?_⟩, rfl⟩ <;> intro j <;> have := hx j <;>
      by_cases g : j ∈ s <;> simp [y, g] at this ⊢ <;> (try split) <;> omega
  · rintro ⟨p, _, _, hp, g⟩
    have hj (j : Fin 4) : chart p false j ≤ x j := by
      by_cases h : j ∈ s
      · have h1 := chart_mono (g j h) false j
        simpa [P, flat_chart, y] using h1
      obtain ⟨i, hi⟩ := hne
      have h1 := chart_mono (g i hi) false j
      simpa [P, flat_chart, y, h] using h1
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
    rw [chart_sum, hsum] at h1
    omega
  · intro u h
    obtain ⟨i, hi, hn⟩ := Finset.exists_of_ssubset h
    let z (j : Fin 4) := x j + if j = i then 1 else 0
    refine ⟨flat z, flat_good ?_, flat_le rfl ?_, ?_, ?_⟩
    · intro j
      have := hx j
      unfold z
      split <;> omega
    · intro j
      have := hx j
      unfold z
      by_cases g : j = i
      · subst j; simp [hi] at this ⊢; omega
      simp only [g, ite_false]
      split_ifs at this <;> omega
    · rw [flat_sum]
      unfold z
      rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq']
      simp
    · intro l hl
      apply flat_le rfl
      intro j
      rw [flat_chart]
      have : i ≠ l := by rintro rfl; contradiction
      unfold z y
      by_cases g : j = i
      · simp [g, hi, this]
      simp only [g, ite_false]
      split <;> omega

end Junction
