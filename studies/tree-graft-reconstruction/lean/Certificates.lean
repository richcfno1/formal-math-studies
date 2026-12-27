import Perturb

/-!
Tight upper bounds using two entries for a stem, two for the distance to
a specified site, and four entries for a pair of independent grafts.
-/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)

variable (U W : Profile X I)

def reachLimit (a : X) (i j : I) :=
  max (U.cap i + T.d (U.site j) a) (U.cap j + T.d (U.site i) a) -
    T.d (U.site i) (U.site j)

theorem reach_bound {p : Bud X} (hp : fits T U p) (a : X) (i j : I) :
    reach T p a ≤ reachLimit T U a i j := by
  have hf := T.four p.z a (U.site i) (U.site j)
  rw [T.symm a (U.site i), T.symm a (U.site j)] at hf
  unfold reach reachLimit
  unfold fits reach at hp
  rw [le_sub_iff_add_le]
  rcases le_max_iff.mp hf with hl | hr
  · exact le_max_of_le_left (by linarith [hp i])
  · exact le_max_of_le_right (by linarith [hp j])

theorem reach_exact {p : Bud X} (hp : fits T U p) (a : X) {i j : I}
    (ht : active T U p i j) :
    reach T p a = reachLimit T U a i j := by
  refine le_antisymm (reach_bound T U hp a i j) ?_
  obtain ⟨hi, hj, hz⟩ := ht
  unfold reachLimit reach
  unfold reach at hi hj
  rw [sub_le_iff_le_add]
  have hb := T.triangle (U.site j) p.z a
  have ha := T.triangle (U.site i) p.z a
  rw [T.symm (U.site j) p.z] at hb
  rw [T.symm (U.site i) p.z] at ha
  exact max_le (by linarith) (by linarith)

def pairLimit (i j k l : I) :=
  max (U.cap i + reachLimit T W (U.site j) k l)
    (U.cap j + reachLimit T W (U.site i) k l) - T.d (U.site i) (U.site j)

theorem pair_bound {p q : Bud X} (hp : fits T U p) (hq : fits T W q) (i j k l : I) :
    gap T p q ≤ pairLimit T U W i j k l := by
  have h := reach_bound T U hp q.z i j
  have h₁ := reach_bound T W hq (U.site j) k l
  have h₂ := reach_bound T W hq (U.site i) k l
  unfold reachLimit at h
  unfold reach at h h₁ h₂
  rw [T.symm q.z (U.site j)] at h₁
  rw [T.symm q.z (U.site i)] at h₂
  unfold pairLimit gap
  rw [le_sub_iff_add_le]
  rw [le_sub_iff_add_le] at h
  rcases le_max_iff.mp h with h' | h'
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem pair_exact {p q : Bud X} (hp : fits T U p) (hq : fits T W q) {i j k l : I}
    (hu : active T U p i j) (hw : active T W q k l) :
    gap T p q = pairLimit T U W i j k l := by
  have h := reach_exact T U hp q.z hu
  unfold pairLimit
  rw [← reach_exact T W hq _ hw, ← reach_exact T W hq _ hw]
  unfold reachLimit reach at h
  unfold gap reach
  rw [h, T.symm q.z (U.site j), T.symm q.z (U.site i)]
  rw [sub_add_eq_add_sub, ← max_add_add_right]
  simp only [add_assoc]

variable [Fintype I] [Nonempty I]

theorem reach_test (a : X) (b : ℝ) :
    b ≤ reach T (apex T U) a ↔ ∀ i j, b ≤ reachLimit T U a i j := by
  obtain ⟨hp, i, j, ht⟩ := apex_optimal T U
  exact ⟨fun h u v => h.trans (reach_bound T U hp a u v),
    fun h => by rw [reach_exact T U hp a ht]; exact h i j⟩

theorem pair_test (b : ℝ) :
    b ≤ gap T (apex T U) (apex T W) ↔ ∀ i j k l, b ≤ pairLimit T U W i j k l := by
  obtain ⟨hp, i, j, hu⟩ := apex_optimal T U
  obtain ⟨hq, k, l, hw⟩ := apex_optimal T W
  exact ⟨fun h a b c d => h.trans (pair_bound T U W hp hq a b c d),
    fun h => by rw [pair_exact T U W hp hq hu hw]; exact h i j k l⟩

theorem local_attainment (p q : Bud X) (hp : fits T U p) (hq : fits T W q) :
    gap T p q = gap T (apex T U) (apex T W) ↔
    T.d (apex T U).z p.z + p.h = (apex T U).h ∧
    T.d (apex T W).z q.z + q.h = (apex T W).h ∧
    T.d p.z q.z = T.d p.z (apex T U).z + T.d (apex T U).z (apex T W).z +
      T.d (apex T W).z q.z := by
  have h := (cone_iff T U p).mp hp
  have k := (cone_iff T W q).mp hq
  have h₁ := T.triangle p.z (apex T U).z q.z
  have h₂ := T.triangle (apex T U).z (apex T W).z q.z
  rw [T.symm (apex T U).z p.z] at h ⊢
  unfold gap
  constructor
  · intro he
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _, _⟩
    linarith

end Graft

end

/-!
The comparison applies in every isometric extension of the backbone.
Conversely, the independent-stem construction produces a distance table
with the tree four-point property.
-/

noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)

variable {Y : Type} (S : Tree Y) (f : X → Y)

def along (U : Profile X I) : Profile Y I := ⟨f ∘ U.site, U.cap⟩

def candidate (U : Profile X I) (p : Y) := ∀ i, S.d p (f (U.site i)) ≤ U.cap i

theorem as_bud (U : Profile X I) (p : Y) :
    candidate S f U p ↔ fits S (along f U) ⟨p,0⟩ := by
  simp [candidate, fits, reach, along]

variable [Fintype I] [Nonempty I]

theorem extension_bound (hf : ∀ a b, S.d (f a) (f b) = T.d a b)
    (U W : Profile X I) (p q : Y)
    (hp : candidate S f U p) (hq : candidate S f W q) :
    S.d p q ≤ gap T (apex T U) (apex T W) := by
  refine (pair_test T U W _).mpr ?_
  intro i j k l
  have hh := pair_bound S (along f U) (along f W) ((as_bud S f U p).mp hp)
    ((as_bud S f W q).mp hq) i j k l
  simpa [gap, pairLimit, reachLimit, along, hf] using hh

theorem extension_nonneg (hf : ∀ a b, S.d (f a) (f b) = T.d a b)
    (U : Profile X I) (p : Y) (hp : candidate S f U p) :
    0 ≤ (apex T U).h := by
  refine (apex_nonneg T U).mpr ?_
  intro i j
  have hh := slack_bound S _ ((as_bud S f U p).mp hp) i j
  simpa [slack, along, hf] using hh

variable {L : Type} (P : L → Bud X)

def table (a b : L) : ℝ := by
  classical
  exact if a = b then 0 else gap T (P a) (P b)

theorem table_symm (a b : L) : table T P a b = table T P b a := by
  by_cases h : a = b
  · rw [h]
  · simp [table, h, Ne.symm h, gap_symm T (P a) (P b)]

theorem table_diag (a : L) : table T P a a = 0 := by simp [table]

variable (hw : ∀ a, 0 ≤ (P a).h)
include hw

theorem table_nonneg (a b : L) : 0 ≤ table T P a b := by
  by_cases h : a = b
  · rw [h, table_diag]
  · simp only [table, ite_eq_right h, gap]
    exact add_nonneg (add_nonneg (T.nonneg _ _) (hw a)) (hw b)

theorem table_triangle (a b c : L) : table T P a c ≤ table T P a b + table T P b c := by
  by_cases hab : a = b
  · rw [hab, table_diag, zero_add]
  by_cases hbc : b = c
  · rw [hbc, table_diag, add_zero]
  by_cases hac : a = c
  · rw [hac, table_diag]
    exact add_nonneg (table_nonneg T P hw _ _) (table_nonneg T P hw _ _)
  simp only [table, ite_eq_right hab, ite_eq_right hbc, ite_eq_right hac, gap]
  linarith [T.triangle (P a).z (P b).z (P c).z, hw b]

theorem table_four (a b c e : L) :
    table T P a b + table T P c e ≤
      max (table T P a c + table T P b e) (table T P a e + table T P b c) := by
  by_cases hab : a = b
  · rw [hab, table_diag, zero_add, table_symm T P b c]
    exact le_max_of_le_left (table_triangle T P hw _ _ _)
  by_cases hce : c = e
  · rw [hce, table_diag, add_zero, table_symm T P b e]
    exact le_max_of_le_left (table_triangle T P hw _ _ _)
  by_cases hac : a = c
  · subst c
    rw [table_symm T P b a, add_comm (table T P a b)]
    exact le_max_right _ _
  by_cases hbe : b = e
  · subst e
    rw [table_symm T P b c]
    exact le_max_right _ _
  by_cases hae : a = e
  · subst e
    rw [table_symm T P b a, table_symm T P c a, add_comm (table T P a b)]
    exact le_max_left _ _
  by_cases hbc : b = c
  · subst c
    exact le_max_left _ _
  simp only [table, ite_eq_right hab, ite_eq_right hce, ite_eq_right hac, ite_eq_right hbe, ite_eq_right hae, ite_eq_right hbc, gap]
  rcases le_max_iff.mp (T.four (P a).z (P b).z (P c).z (P e).z) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

omit hw

def combine (R : L → Bud X) : X ⊕ L → Bud X
  | .inl a => ⟨a,0⟩
  | .inr i => R i

theorem back_table (a b : X) : table T (combine P) (.inl a) (.inl b) = T.d a b := by
  by_cases h : a = b
  · rw [h, table_diag, T.self]
  · simp [table, combine, h, gap]

theorem leaf_table (i : L) (a : X) : table T (combine P) (.inr i) (.inl a) =
    reach T (P i) a := by simp [table, combine, gap, reach]

theorem joint_table {i j : L} (h : i ≠ j) : table T (combine P) (.inr i) (.inr j) =
    gap T (P i) (P j) := by simp [table, combine, h]

end Graft
