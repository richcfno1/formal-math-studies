import Continuity

/-!
Classify masked measurements for two fixed circuits in the same binary
response class. Binary coordinates outside the mask may be set arbitrarily.
-/

namespace Shunt
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Net V}
  {g z : V → ℝ} {S : Finset V}

/-- Exactly the marked coordinates are strictly intermediate. -/
def Patch (S : Finset V) (z g : V → ℝ) :=
  (∀ i ∈ S, 0 < g i ∧ g i < 1) ∧ ∀ i ∉ S, g i = z i

def Hit (x y : V → ℝ) (S : Finset V) := ∃ i ∈ S, y i < x i

def Forced (x y : V → ℝ) (S : Finset V) := ¬ (Hit x y S ↔ Hit y x S)

def middle (S : Finset V) (z : V → ℝ) (i : V) := if i ∈ S then 1/2 else z i

omit [Fintype V] in
theorem patch_middle (S : Finset V) (z : V → ℝ) : Patch S z (middle S z) := by
  constructor
  · intro i hi
    norm_num [middle, hi]
  · intro i hi
    simp [middle,hi]

omit [Fintype V] [DecidableEq V] in
theorem patch_nn (hz : Binary z) (hg : Patch S z g) (i : V) : 0 ≤ g i := by
  by_cases hi : i ∈ S
  · exact (hg.1 i hi).1.le
  · rw [hg.2 i hi]
    exact binary_nn hz i

omit [Fintype V] [DecidableEq V] in
theorem patch_mono {x y : V → ℝ} (h : ¬ Hit x y S) (i : V) (hi : i ∈ S) : x i ≤ y i :=
  le_of_not_gt (fun e => h ⟨i,hi,e⟩)

omit [DecidableEq V] in
theorem shift_eq (i : V) (hg : g i = 0 ∨ g i = 1) : shift A B g i = 0 := by
  rcases hg with h | h <;> simp [shift,h]

omit [DecidableEq V] in
theorem ratio_pos {i : V} (hi : base B i < base A i) : 0 < ratioGap A B i := by
  rw [ratioGap,sub_pos,div_lt_div_iff₀ (base_pos A i) (base_pos B i)]
  exact mul_self_lt_mul_self (base_pos B i).le hi

omit [DecidableEq V] in
theorem shift_pos (hz : Binary z) (hg : Patch S z g) {i : V} (hi : i ∈ S)
    (hb : base B i < base A i) : 0 < shift A B g i := by
  have hn := patch_nn hz hg
  exact mul_pos (mul_pos (mul_pos (hg.1 i hi).1 (sub_pos.mpr (hg.1 i hi).2))
    (mul_pos (volt_bounds A hn i).1 (volt_bounds B hn i).1)) (ratio_pos hb)

omit [DecidableEq V] in
theorem shift_zero (hz : Binary z) (hg : Patch S z g) {i : V}
    (he : i ∈ S → base A i = base B i) : shift A B g i = 0 := by
  by_cases hi : i ∈ S
  · simp [shift,ratioGap,he hi]
  · apply shift_eq
    rw [hg.2 i hi]
    exact hz i

theorem patch_lt (h : Match A B) (hz : Binary z) (hg : Patch S z g)
    (hp : Hit (base A) (base B) S) (hn : ¬ Hit (base B) (base A) S) :
    response B g < response A g := by
  rw [← sub_pos, match_diff A B h (patch_nn hz hg)]
  obtain ⟨j,hj,hlt⟩ := hp
  refine sum_pos' ?_ ⟨j,mem_univ _,shift_pos hz hg hj hlt⟩
  intro i _
  by_cases hi : i ∈ S
  · rcases (patch_mono hn i hi).eq_or_lt with he | hlt'
    · exact (shift_zero hz hg (fun _ => he.symm)).ge
    · exact (shift_pos hz hg hi hlt').le
  · exact (shift_zero hz hg (fun x => (hi x).elim)).ge

theorem patch_eq (h : Match A B) (hz : Binary z) (hg : Patch S z g)
    (hp : ¬ Hit (base A) (base B) S) (hn : ¬ Hit (base B) (base A) S) :
    response A g = response B g := by
  rw [← sub_eq_zero, match_diff A B h (patch_nn hz hg)]
  exact sum_eq_zero fun i _ => shift_zero hz hg fun hi =>
    le_antisymm (patch_mono hp i hi) (patch_mono hn i hi)

theorem match_symm (h : Match A B) : Match B A := ⟨h.1.symm,h.2.symm⟩

theorem forced_ne (h : Match A B) (hz : Binary z) (hg : Patch S z g)
    (hf : Forced (base A) (base B) S) : response A g ≠ response B g := by
  by_cases hp : Hit (base A) (base B) S
  · exact (patch_lt h hz hg hp fun hn => hf (iff_of_true hp hn)).ne'
  · have hn : Hit (base B) (base A) S := by
      by_contra h'
      exact hf (iff_of_false hp h')
    exact (patch_lt (match_symm h) hz hg hn hp).ne

omit [Fintype V] in
theorem blend_patch {P N : Finset V} (hu : P ∪ N = S) (hz : Binary z)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    Patch S z (blend (middle P z) (middle N z) t) := by
  subst S
  constructor
  · intro i hi
    obtain ⟨ht₁,ht₂⟩ := ht
    simp only [mem_union] at hi
    unfold blend middle
    rcases hz i with e | e <;> rw [e] <;> split_ifs <;>
      first | (constructor <;> linarith) | tauto
  · intro i hi
    simp only [mem_union, not_or] at hi
    simp [blend,middle,hi.1,hi.2]
    ring

/-- In the mixed case each sufficiently small signed response difference,
including zero, can be achieved while keeping the exact mask. -/
theorem mixed_interval (h : Match A B) (hz : Binary z)
    (hp : Hit (base A) (base B) S) (hn : Hit (base B) (base A) S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, |d| < ε →
      ∃ g, Patch S z g ∧ response A g - response B g = d := by
  let P := S.filter fun i => base B i < base A i
  let N := S.filter fun i => base A i ≤ base B i
  have hu : N ∪ P = S := by
    ext i
    simp only [mem_union,N,P,mem_filter]
    rcases le_or_gt (base A i) (base B i) with hl | hl <;> tauto
  have hp' : Hit (base A) (base B) P := by
    obtain ⟨i,hi,he⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩,he⟩
  have hn' : Hit (base B) (base A) N := by
    obtain ⟨i,hi,he⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨hi,he.le⟩,he⟩
  have h1 := patch_lt h hz (patch_middle P z) hp' (by
    rintro ⟨i,hi,e⟩
    exact e.asymm (mem_filter.mp hi).2)
  have h0 := patch_lt (match_symm h) hz (patch_middle N z) hn' (by
    rintro ⟨i,hi,e⟩
    exact e.not_ge (mem_filter.mp hi).2)
  let f := fun t => response A (blend (middle N z) (middle P z) t) -
    response B (blend (middle N z) (middle P z) t)
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_blend A (patch_nn hz (patch_middle N z)) (patch_nn hz (patch_middle P z))).sub
      (continuous_blend B (patch_nn hz (patch_middle N z)) (patch_nn hz (patch_middle P z)))
  have ha : f 0 < 0 := by
    have hh : blend (middle N z) (middle P z) 0 = middle N z := by funext i; simp [blend]
    simpa [f,hh] using sub_neg.mpr h0
  have hb : 0 < f 1 := by
    have hh : blend (middle N z) (middle P z) 1 = middle P z := by funext i; simp [blend]
    simpa [f,hh] using sub_pos.mpr h1
  refine ⟨min (-f 0) (f 1), lt_min (neg_pos.mpr ha) hb, ?_⟩
  intro d hd
  have hh : d ∈ Set.Ioo (f 0) (f 1) := by
    rw [lt_min_iff, abs_lt, abs_lt] at hd
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hc hh
  exact ⟨_,blend_patch hu hz ht,he⟩

theorem forced_iff (h : Match A B) (hz : Binary z) :
    Forced (base A) (base B) S ↔ ∀ g, Patch S z g → response A g ≠ response B g := by
  refine ⟨fun hf _ hg => forced_ne h hz hg hf, ?_⟩
  intro hf hh
  by_cases hp : Hit (base A) (base B) S
  · obtain ⟨_,he,hp'⟩ := mixed_interval h hz hp (hh.mp hp)
    obtain ⟨g,hg,hd⟩ := hp' 0 (by simpa using he)
    exact hf g hg (sub_eq_zero.mp hd)
  · exact hf _ (patch_middle S z) (patch_eq h hz (patch_middle S z) hp (mt hh.mpr hp))

theorem attain_mask (h : Match A B) (hz : Binary z) (S : Finset V) :
    ∃ g, Patch S z g ∧ (response A g ≠ response B g ↔ Forced (base A) (base B) S) := by
  by_cases hf : Forced (base A) (base B) S
  · exact ⟨_,patch_middle S z,iff_of_true (forced_ne h hz (patch_middle S z) hf) hf⟩
  have hh := mt (forced_iff h hz).mpr hf
  push Not at hh
  obtain ⟨g,hg,he⟩ := hh
  exact ⟨g,hg,iff_of_false (not_not.mpr he) hf⟩

end
end Shunt
