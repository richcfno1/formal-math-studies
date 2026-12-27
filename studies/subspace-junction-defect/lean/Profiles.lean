import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Relative positions of a variable subspace and two fixed subspaces. -/

noncomputable section
namespace Junction
open Submodule Module

/-- Common, exterior, left only, right only and diagonal ranks. -/
structure Shape where
  k : ℤ
  o : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr

def size (p : Shape) : ℤ := p.k + p.o + p.b + p.c + p.d

def Good (p : Shape) : Prop :=
  0 ≤ p.k ∧ 0 ≤ p.o ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d

/-- The six incidence coordinates. The last two are projection ranks. -/
def Below (p q : Shape) : Prop :=
  p.k ≤ q.k ∧ p.o ≤ q.o ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧
  p.b + p.d ≤ q.b + q.d ∧ p.c + p.d ≤ q.c + q.d

theorem shape_ext {p q : Shape} (hk : p.k = q.k) (ho : p.o = q.o) (hb : p.b = q.b)
    (hc : p.c = q.c) (hd : p.d = q.d) : p = q := by
  cases p; cases q; congr

theorem below_self (p : Shape) : Below p p :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem below_trans {p q r : Shape} (hp : Below p q) (hq : Below q r) : Below p r := by
  unfold Below at *
  omega

theorem size_mono {p q : Shape} (h : Below p q) : size p ≤ size q := by
  unfold Below at h
  unfold size
  omega

theorem below_eq {p q : Shape} (h : Below p q) (hs : size q ≤ size p) : p = q := by
  unfold Below at h
  unfold size at hs
  apply shape_ext <;> omega

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}

def rk (A : Submodule K V) : ℤ := finrank K A

theorem rk_mono (h : A ≤ S) : rk A ≤ rk S := by
  unfold rk
  exact_mod_cast finrank_mono h

omit [FiniteDimensional K V] in
theorem rk_nonneg (A : Submodule K V) : 0 ≤ rk A := Int.natCast_nonneg _

theorem rk_mod (A B : Submodule K V) :
    rk (A ⊔ B) + rk (A ⊓ B) = rk A + rk B := by
  unfold rk
  exact_mod_cast finrank_sup_add_finrank_inf_eq A B

theorem slice_mono (h : A ≤ S) (g : B ≤ C) :
    rk (A ⊓ C) - rk (A ⊓ B) ≤ rk (S ⊓ C) - rk (S ⊓ B) := by
  have e : (A ⊓ C) ⊓ (S ⊓ B) = A ⊓ B :=
    le_antisymm (inf_le_inf inf_le_left inf_le_right)
      (le_inf (inf_le_inf le_rfl g) (inf_le_inf h le_rfl))
  have he := rk_mod (A ⊓ C) (S ⊓ B)
  rw [e] at he
  have hb := rk_mono (sup_le (inf_le_inf h (le_refl C)) (inf_le_inf (le_refl S) g))
  omega

def profile (B C A : Submodule K V) : Shape where
  k := rk (A ⊓ (B ⊓ C))
  o := rk A - rk (A ⊓ (B ⊔ C))
  b := rk (A ⊓ B) - rk (A ⊓ (B ⊓ C))
  c := rk (A ⊓ C) - rk (A ⊓ (B ⊓ C))
  d := rk (A ⊓ (B ⊔ C)) + rk (A ⊓ (B ⊓ C)) - rk (A ⊓ B) - rk (A ⊓ C)

/-- The profile of the whole space serves as an upper bound. -/
def frame (B C : Submodule K V) : Shape :=
  ⟨rk (B ⊓ C), rk (⊤ : Submodule K V) - rk (B ⊔ C),
    rk B - rk (B ⊓ C), rk C - rk (B ⊓ C), 0⟩

def Fits (B C : Submodule K V) (p : Shape) : Prop := Good p ∧ Below p (frame B C)

omit [FiniteDimensional K V] in
theorem profile_size (B C A : Submodule K V) : size (profile B C A) = rk A := by
  simp only [profile, size]
  omega

theorem profile_top (B C : Submodule K V) :
    profile B C ⊤ = frame B C := by
  have h := rk_mod B C
  apply shape_ext <;> simp only [profile, frame, top_inf_eq]
  omega

omit [FiniteDimensional K V] in
theorem profile_bot (B C : Submodule K V) :
    profile B C ⊥ = ⟨0,0,0,0,0⟩ := by
  simp only [profile, bot_inf_eq]
  simp [rk, finrank_bot]

theorem defect_formula (B C A : Submodule K V) :
    (profile B C A).d = rk (A ⊓ (B ⊔ C)) - rk ((A ⊓ B) ⊔ (A ⊓ C)) := by
  have h := rk_mod (A ⊓ B) (A ⊓ C)
  have hm : (A ⊓ B) ⊓ (A ⊓ C) = A ⊓ (B ⊓ C) := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [hm] at h
  simp only [profile]
  omega

omit [FiniteDimensional K V] in
theorem dist_le (A B C : Submodule K V) :
    (A ⊓ B) ⊔ (A ⊓ C) ≤ A ⊓ (B ⊔ C) :=
  sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

theorem profile_good (B C A : Submodule K V) : Good (profile B C A) := by
  refine ⟨rk_nonneg _, sub_nonneg.mpr (rk_mono inf_le_left),
    sub_nonneg.mpr (rk_mono (inf_le_inf le_rfl inf_le_left)),
    sub_nonneg.mpr (rk_mono (inf_le_inf le_rfl inf_le_right)), ?_⟩
  rw [defect_formula]
  exact sub_nonneg.mpr (rk_mono (dist_le A B C))

theorem profile_mono (B C : Submodule K V) (h : A ≤ S) : Below (profile B C A) (profile B C S) := by
  have he := slice_mono h (le_top : (B ⊔ C) ≤ (⊤ : Submodule K V))
  rw [inf_top_eq, inf_top_eq] at he
  refine ⟨rk_mono (inf_le_inf h le_rfl), he, slice_mono h inf_le_left,
    slice_mono h inf_le_right, ?_, ?_⟩
  · have := slice_mono h (le_sup_right : C ≤ B ⊔ C)
    simp only [profile]; omega
  · have := slice_mono h (le_sup_left : B ≤ B ⊔ C)
    simp only [profile]; omega

theorem profile_fits (B C A : Submodule K V) : Fits B C (profile B C A) :=
  ⟨profile_good B C A, by rw [← profile_top]; exact profile_mono B C le_top⟩

end Junction
