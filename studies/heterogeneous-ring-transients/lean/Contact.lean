import Paths
import Mathlib.Data.Finset.Max

/-! Minimizing prefixes that touch a slow site on a nonnegative-drift ring. -/

noncomputable section
namespace Traffic

open Classical

variable {s v : ℤ → ℝ} {c δ : ℝ} {n d t : ℕ} {i : ℤ}

def Touch (v : ℤ → ℝ) (c : ℝ) (i : ℤ) (d : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ d ∧ v (i+j) = c

def visits (v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : Finset ℕ :=
  (Finset.range (2*(n-1)+1)).filter (Touch v c i)

def contact (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  if h : (visits v c n i).Nonempty then
    (visits v c n i).inf' h (drift s c i)
  else 0

theorem long_touch (hv : FloorSpeed v c n) (i : ℤ) (h : n-1 ≤ d) : Touch v c i d := by
  obtain ⟨j,a,b⟩ := hv.2 i
  exact ⟨j,by omega,b⟩

theorem contact_exists (hv : FloorSpeed v c n) (i : ℤ) : (visits v c n i).Nonempty :=
  ⟨n-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), long_touch hv i le_rfl⟩⟩

theorem contact_hit (s : ℤ → ℝ) (hv : FloorSpeed v c n) (i : ℤ) :
    ∃ d, d ≤ 2*(n-1) ∧ Touch v c i d ∧ drift s c i d = contact s v c n i := by
  obtain ⟨d,b,e⟩ := Finset.exists_mem_eq_inf' (contact_exists hv i) (drift s c i)
  obtain ⟨a,f⟩ := Finset.mem_filter.mp b
  rw [Finset.mem_range] at a
  exact ⟨d,by omega,f,by rw [contact, dite_eq_left (contact_exists hv i), e]⟩

theorem short_contact (s : ℤ → ℝ) (hv : FloorSpeed v c n) (hd : d ≤ 2*(n-1))
    (h : Touch v c i d) : contact s v c n i ≤ drift s c i d := by
  rw [contact, dite_eq_left (contact_exists hv i)]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)

theorem contact_le (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (h : Touch v c i d) :
    contact s v c n i ≤ drift s c i d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases b : d ≤ 2*(n-1)
    · exact short_contact s hv b h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show n ≤ d by omega)
    rw [drift_add, hs]
    exact (ih l (by omega) (long_touch hv _ (by omega))).trans (le_add_of_nonneg_right hδ)

theorem contact_extra (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (i : ℤ) (d : ℕ) :
    contact s v c n i ≤ drift s c i d + δ := by
  have h := contact_le hn hs hδ hv (long_touch (d := d+n) hv i (by omega))
  rwa [drift_add, hs] at h

theorem work_under (s : ℤ → ℝ) (hv : FloorSpeed v c n)
    (ht : 2*(n-1) ≤ t) (i : ℤ) : work s v c t i ≤ contact s v c n i := by
  obtain ⟨d,b,⟨j,a,w⟩,e⟩ := contact_hit s hv i
  have h := work_le s v c i a (b.trans ht)
  rwa [cost, w, sub_self, mul_zero, add_zero, e] at h

def Tests (s v : ℤ → ℝ) (c : ℝ) (n t : ℕ) (i : ℤ) : Prop :=
  ∀ d j, j ≤ d → d < n-1 → contact s v c n i ≤ cost s v c i t d j

theorem contact_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (ht : 2*(n-1) ≤ t) (i : ℤ) :
    work s v c t i = contact s v c n i ↔ Tests s v c n t i := by
  constructor
  · intro h d j a b
    rw [← h]
    exact work_le _ _ _ _ a (by omega)
  · intro h
    apply le_antisymm (work_under s hv ht i)
    obtain ⟨d,j,a,b,e⟩ := work_attains s v c i t
    rw [e]
    rcases lt_or_ge d (n-1) with w|w
    · exact h d j a w
    · rw [cost]
      exact (contact_le hn hs hδ hv (long_touch hv i w)).trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr b))
          (sub_nonneg.mpr (hv.1 _))))

def Separated (v : ℤ → ℝ) (c ε : ℝ) : Prop := ∀ i, v i = c ∨ ε ≤ v i - c

theorem contact_by (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) {ε : ℝ} (he : 0 ≤ ε) (sep : Separated v c ε)
    (ht : 2*(n-1) ≤ t) (h : δ ≤ ((t : ℝ) - ((n-2 : ℕ) : ℝ)) * ε) (i : ℤ) :
    work s v c t i = contact s v c n i := by
  refine (contact_iff hn hs hδ hv ht i).mpr ?_
  intro d j a b
  rw [cost]
  rcases sep (i+j) with w|w
  · rw [w, sub_self, mul_zero, add_zero]
    exact contact_le hn hs hδ hv ⟨j,a,w⟩
  · have u : (d : ℝ) ≤ ((n-2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have q : (d : ℝ) ≤ t := Nat.cast_le.mpr (by omega)
    apply (contact_extra hn hs hδ hv i d).trans
    exact add_le_add_right (h.trans (mul_le_mul (sub_le_sub_left u _) w he
      (sub_nonneg.mpr q))) _

end Traffic
