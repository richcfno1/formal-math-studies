import Nine

/-! Prevalence endpoints and complete incompatibility certificates. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev Record (ι : Type) := ι × ι × ℝ

def records (B : Box ι) : Finset (Record ι) := univ.biUnion fun i =>
  univ.biUnion fun j => (routes (graph B) (plus i) (minus j)).image fun a => (i,j,a)

def passes (B : Box ι) (r : Record ι) := safe B r.1 r.2.1 (Real.exp (-r.2.2))
def low (B : Box ι) (r : Record ι) := left B r.1 r.2.1 (Real.exp (-r.2.2))
def high (B : Box ι) (r : Record ι) := right B r.1 r.2.1 (Real.exp (-r.2.2))

def lower (B : Box ι) : ℝ :=
  (insert 0 ((records B).image (low B))).max' (insert_nonempty _ _)

def upper (B : Box ι) : ℝ :=
  (insert 1 ((records B).image (high B))).min' (insert_nonempty _ _)

def structural (B : Box ι) :=
  Clean (routes (graph B)) ∧ ∀ r ∈ records B, passes B r

def compatible (B : Box ι) := structural B ∧ lower B ≤ upper B

variable {B : Box ι} {p : ℝ}

theorem mem_records (i j : ι) (a : ℝ) :
    (i,j,a) ∈ records B ↔ a ∈ routes (graph B) (plus i) (minus j) := by
  simp [records]

theorem lower_iff : lower B ≤ p ↔ 0 ≤ p ∧ ∀ r ∈ records B, low B r ≤ p := by
  simp [lower,max'_le_iff]

theorem upper_iff : p ≤ upper B ↔ p ≤ 1 ∧ ∀ r ∈ records B, p ≤ high B r := by
  simp [upper,le_min'_iff]

theorem lower_hit (B : Box ι) : lower B = 0 ∨ ∃ r ∈ records B, low B r = lower B := by
  have h : lower B ∈ insert 0 ((records B).image (low B)) := max'_mem _ _
  simpa only [mem_insert,mem_image] using h

theorem upper_hit (B : Box ι) : upper B = 1 ∨ ∃ r ∈ records B, high B r = upper B := by
  have h : upper B ∈ insert 1 ((records B).image (high B)) := min'_mem _ _
  simpa only [mem_insert,mem_image] using h

theorem identified (h : Regular B) :
    Realizes B p ↔ Inside p ∧ structural B ∧ lower B ≤ p ∧ p ≤ upper B := by
  rw [lower_iff,upper_iff]
  constructor
  · intro hx
    have hp := hx.1
    obtain ⟨hc,hu⟩ := (criterion h hp).mp hx
    have all (r : Record ι) (hr : r ∈ records B) :
        passes B r ∧ low B r ≤ p ∧ p ≤ high B r := by
      rcases r with ⟨i,j,a⟩
      exact (path_iff h hp i j a).mp (hu i j a ((mem_records i j a).mp hr))
    exact ⟨hp,⟨hc,fun r hr => (all r hr).1⟩,⟨hp.1.le,fun r hr => (all r hr).2.1⟩,
      hp.2.le,fun r hr => (all r hr).2.2⟩
  · rintro ⟨hp,⟨hc,hs⟩,⟨_,hl⟩,_,hu⟩
    refine (criterion h hp).mpr ⟨hc,fun i j a ha => ?_⟩
    have hr := (mem_records i j a).mpr ha
    exact (path_iff h hp i j a).mpr ⟨hs (i,j,a) hr,hl (i,j,a) hr,hu (i,j,a) hr⟩

omit [DecidableEq ι] [Fintype ι] in
theorem low_pos (h : Regular B) (r : Record ι) : 0 < low B r :=
  (div_pos (Real.exp_pos _) (sub_pos.mpr (h.roomL r.1))).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))

omit [DecidableEq ι] [Fintype ι] in
theorem high_lt (h : Regular B) (r : Record ι) : high B r < 1 :=
  ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (sub_lt_self _ (div_pos (Real.exp_pos _) (h.roomR r.1)))

theorem open_ends (h : Regular B) (hn : (records B).Nonempty) :
    0 < lower B ∧ upper B < 1 := by
  obtain ⟨r,hr⟩ := hn
  exact ⟨(low_pos h r).trans_le ((lower_iff.mp le_rfl).2 _ hr),
    ((upper_iff.mp le_rfl).2 _ hr).trans_lt (high_lt h r)⟩

theorem closed_range (h : Regular B) (hn : (records B).Nonempty) :
    Realizes B p ↔ structural B ∧ lower B ≤ p ∧ p ≤ upper B := by
  rw [identified h]
  exact and_iff_right_of_imp (fun h₁ =>
    ⟨(open_ends h hn).1.trans_le h₁.2.1,h₁.2.2.trans_lt (open_ends h hn).2⟩)

theorem compatible_iff (h : Regular B) : compatible B ↔ ∃ p, Realizes B p := by
  constructor
  · rintro ⟨hs,hl⟩
    by_cases he : (records B).Nonempty
    · exact ⟨_,(closed_range h he).mpr ⟨hs,le_rfl,hl⟩⟩
    · rw [not_nonempty_iff_eq_empty] at he
      refine ⟨1/2,(identified h).mpr ⟨⟨by norm_num,by norm_num⟩,hs,?_,?_⟩⟩
      · simp [lower_iff,he]
      · norm_num [upper_iff,he]
  · rintro ⟨p,hp⟩
    obtain ⟨_,hs,hl,hu⟩ := (identified h).mp hp
    exact ⟨hs,hl.trans hu⟩

end Panel
