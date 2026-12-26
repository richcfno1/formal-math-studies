import Flags


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


def Selection (B C : Submodule K V) (F : Shape → Submodule K V) : Prop :=
  ∀ p, Fits B C p → profile B C (F p) = p

def Ordered (B C : Submodule K V) (F : Shape → Submodule K V) : Prop :=
  ∀ p q, Fits B C p → Fits B C q → Below p q → F p ≤ F q

def Isometric (B C : Submodule K V) (F : Shape → Submodule K V) : Prop :=
  ∀ p q, Fits B C p → Fits B C q → edits (F p) (F q) = rho p q

theorem isometric_ordered {F : Shape → Submodule K V} (hf : Selection B C F) :
    Isometric B C F ↔ Ordered B C F := by
  constructor
  · intro hi p q hp hq h
    rw [← edits_order, hi p q hp hq, ← profile_size B C (F q), ← profile_size B C (F p),
      hf p hp, hf q hq]
    exact (rho_order _ _).mpr h
  · intro ho p q hp hq
    have := edits_bound B C (F p) (F q)
    rw [hf p hp, hf q hq] at this
    refine le_antisymm ?_ this
    obtain ⟨h1, h2⟩ := pivot_below p q
    have hs : Fits B C (pivot p q) := ⟨pivot_good hp.1 hq.1, below_trans h1 hp.2⟩
    have hu := rk_mono (le_inf (ho _ _ hs hp h1) (ho _ _ hs hq h2))
    rw [← profile_size B C (F (pivot p q)), hf _ hs] at hu
    rw [edits, ← profile_size B C (F p), ← profile_size B C (F q), hf p hp, hf q hq, rho, overlap]
    omega

theorem sandwich {F : Shape → Submodule K V} (hf : Selection B C F) (ho : Ordered B C F)
    {u v : Shape} (hu : Fits B C u) (hv : Fits B C v) (hp : Fits B C p) (hq : Fits B C q)
    (hup : Below u p) (huq : Below u q) (hvp : Below v p) (hvq : Below v q) :
    ∃ r, Below u r ∧ Below v r ∧ Below r p ∧ Below r q := by
  refine ⟨profile B C (F p ⊓ F q), ?_, ?_, ?_, ?_⟩
  · rw [← hf _ hu]
    exact profile_mono _ _ (le_inf (ho _ _ hu hp hup) (ho _ _ hu hq huq))
  · rw [← hf _ hv]
    exact profile_mono _ _ (le_inf (ho _ _ hv hp hvp) (ho _ _ hv hq hvq))
  · have h := profile_mono B C (inf_le_left : F p ⊓ F q ≤ F p)
    rw [hf _ hp] at h
    exact h
  · have h := profile_mono B C (inf_le_right : F p ⊓ F q ≤ F q)
    rw [hf _ hq] at h
    exact h

/-- A four-profile obstruction to simultaneously optimal choices. -/
theorem obstruction {F : Shape → Submodule K V} (hf : Selection B C F) (ho : Ordered B C F) :
    (frame B C).b = 0 ∨ (frame B C).c = 0 ∨
      ((frame B C).b = 1 ∧ (frame B C).c = 1) := by
  have hg := profile_good B C ⊤
  rw [profile_top] at hg
  unfold Good at hg
  have h1 : ¬(2 ≤ (frame B C).b ∧ 1 ≤ (frame B C).c) := by
    intro hn
    obtain ⟨r, hr⟩ := sandwich hf ho (u := left 1) (v := diag 1) (p := ⟨0,0,1,1,0⟩)
      (q := ⟨0,0,1,0,1⟩)
      (by simp only [Fits, Good, Below, left]; omega)
      (by simp only [Fits, Good, Below, diag]; omega)
      (by simp only [Fits, Good, Below]; omega)
      (by simp only [Fits, Good, Below]; omega)
      (by unfold Below left; decide) (by unfold Below left; decide)
      (by unfold Below diag; decide) (by unfold Below diag; decide)
    simp only [Below, left, diag] at hr
    omega
  have h2 : ¬(1 ≤ (frame B C).b ∧ 2 ≤ (frame B C).c) := by
    intro hn
    obtain ⟨r, hr⟩ := sandwich hf ho (u := right 1) (v := diag 1) (p := ⟨0,0,1,1,0⟩)
      (q := ⟨0,0,0,1,1⟩)
      (by simp only [Fits, Good, Below, right]; omega)
      (by simp only [Fits, Good, Below, diag]; omega)
      (by simp only [Fits, Good, Below]; omega)
      (by simp only [Fits, Good, Below]; omega)
      (by unfold Below right; decide) (by unfold Below right; decide)
      (by unfold Below diag; decide) (by unfold Below diag; decide)
    simp only [Below, right, diag] at hr
    omega
  omega

theorem selected_flags (B C : Submodule K V) :
    ∃ W O L R D : ℤ → Submodule K V,
      Flag B C ⊤ (frame B C).k core W ∧ Flag B C ⊤ (frame B C).o outer O ∧
      Flag B C ⊤ (frame B C).b left L ∧ Flag B C ⊤ (frame B C).c right R ∧
      Flag B C ⊤ (min (frame B C).b (frame B C).c) diag D ∧
      ∀ i, D i ≤ L (frame B C).b ⊔ R (frame B C).c := by
  have hg := profile_good B C ⊤
  rw [profile_top] at hg
  unfold Good at hg
  obtain ⟨X, hx⟩ := realized_iff.mpr (show Fits B C ⟨0,0,(frame B C).b,(frame B C).c,0⟩ from by
    simp only [Fits, Good, Below]; omega)
  obtain ⟨W, hw⟩ := flags (g := core) (m := (frame B C).k) (X := ⊤) (B := B) (C := C)
    (by omega) (by simp [core, Good]) (by simp [core, Below])
    (by rw [profile_top]; simp only [core, Below]; omega)
  obtain ⟨O, ho⟩ := flags (g := outer) (m := (frame B C).o) (X := ⊤) (B := B) (C := C)
    (by omega) (by simp [outer, Good]) (by simp [outer, Below])
    (by rw [profile_top]; simp only [outer, Below]; omega)
  obtain ⟨L, hl⟩ := flags (g := left) (m := (frame B C).b) (X := X) (B := B) (C := C)
    (by omega) (by simp [left, Good]) (by simp [left, Below])
    (by rw [hx]; simp only [left, Below]; omega)
  obtain ⟨R, hr⟩ := flags (g := right) (m := (frame B C).c) (X := X) (B := B) (C := C)
    (by omega) (by simp [right, Good]) (by simp [right, Below])
    (by rw [hx]; simp only [right, Below]; omega)
  obtain ⟨D, hd⟩ := flags (g := diag) (m := min (frame B C).b (frame B C).c)
    (X := X) (B := B) (C := C) (by omega) (by simp [diag, Good]) (by simp [diag, Below])
    (by rw [hx]; simp only [diag, Below]; omega)
  refine ⟨W,O,L,R,D,hw,ho,⟨hl.1, fun _ => le_top, hl.2.2⟩,
    ⟨hr.1, fun _ => le_top, hr.2.2⟩,⟨hd.1, fun _ => le_top, hd.2.2⟩, ?_⟩
  intro i
  exact (hd.2.1 i).trans (joint_span hx (hl.2.2 _ (by omega) le_rfl) (hr.2.2 _ (by omega) le_rfl)
    (hl.2.1 _) (hr.2.1 _))

theorem global_section (B C : Submodule K V) :
    (∃ F, Selection B C F ∧ Isometric B C F) ↔
    (frame B C).b = 0 ∨ (frame B C).c = 0 ∨
      ((frame B C).b = 1 ∧ (frame B C).c = 1) := by
  constructor
  · rintro ⟨F, hf, hi⟩
    exact obstruction hf ((isometric_ordered hf).mp hi)
  intro h
  obtain ⟨W, O, L, R, D, hw, ho, hl, hr, hd, hD⟩ := selected_flags B C
  let F (p : Shape) := W p.k ⊔ O p.o ⊔ L p.b ⊔ R p.c ⊔ D p.d
  have hz : (frame B C).d = 0 := rfl
  have hf : Selection B C F := by
    intro p hp
    simp only [Fits, Good, Below] at hp
    exact assembly (hw.2.2 _ (by omega) (by omega)) (ho.2.2 _ (by omega) (by omega))
      (hl.2.2 _ (by omega) (by omega)) (hr.2.2 _ (by omega) (by omega))
      (hd.2.2 _ (by omega) (by omega)) (by omega)
  refine ⟨F, hf, (isometric_ordered hf).mpr ?_⟩
  intro p q hp hq hle
  unfold F
  apply sup_le
  · exact le_sup_of_le_left (sup_le_sup (sup_le_sup (sup_le_sup (hw.1 hle.1)
      (ho.1 hle.2.1)) (hl.1 hle.2.2.1)) (hr.1 hle.2.2.2.1))
  by_cases hh : p.d ≤ q.d
  · exact le_sup_of_le_right (hd.1 hh)
  simp only [Fits, Good, Below] at hp hq hle
  apply (hD p.d).trans
  rw [show (frame B C).b = q.b by omega, show (frame B C).c = q.c by omega]
  exact le_sup_of_le_left (sup_le_sup le_sup_right le_rfl)

end Junction
