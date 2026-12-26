import Common


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


def defect (A B C : Submodule K V) := (profile B C A).d

theorem defect_nonneg (A B C : Submodule K V) : 0 ≤ defect A B C :=
  (profile_good B C A).2.2.2.2

theorem defect_zero (A B C : Submodule K V) :
    defect A B C = 0 ↔ A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  rw [defect, defect_formula, sub_eq_zero]
  constructor
  · intro e
    unfold rk at e
    exact (eq_of_le_of_finrank_le (dist_le _ _ _) (by exact_mod_cast e.le)).symm
  · exact congrArg rk

theorem defect_cycle (A B C : Submodule K V) : defect A B C = defect B C A := by
  have h1 := rk_mod A (B ⊔ C)
  have h2 := rk_mod B (C ⊔ A)
  have h3 := rk_mod B C
  have h4 := rk_mod C A
  have e : B ⊔ (C ⊔ A) = A ⊔ (B ⊔ C) := by rw [← sup_assoc, sup_comm (B ⊔ C)]
  have g : B ⊓ (C ⊓ A) = A ⊓ (B ⊓ C) := by rw [← inf_assoc, inf_comm (B ⊓ C)]
  rw [e] at h2
  rw [inf_comm C A] at h4
  simp only [defect, profile, g, inf_comm B A]
  omega

/-- All possible defect values within separate deletion and insertion budgets. -/
def Window (f p : Shape) (x y e : ℤ) : Prop :=
  0 ≤ e ∧ p.d-x-y ≤ e ∧ e ≤ p.d+x+y ∧
  e ≤ p.b+p.d+y ∧ e ≤ p.c+p.d+y ∧
  e ≤ f.b-p.b+x ∧ e ≤ f.c-p.c+x ∧ e ≤ f.b ∧ e ≤ f.c

variable {x y e : ℤ}

theorem budget_window (B C : Submodule K V) (h : Budget A T x y) :
    Window (frame B C) (profile B C A) x y (defect T B C) := by
  have h1 := profile_mono B C (inf_le_left : A ⊓ T ≤ A)
  have h2 := profile_mono B C (inf_le_right : A ⊓ T ≤ T)
  have h3 := profile_fits B C T
  have h4 : (frame B C).d = 0 := rfl
  simp only [Budget, loss, inf_comm T A, ← profile_size B C] at h
  simp only [Window, defect, Below, Fits, Good, size] at h1 h2 h3 h ⊢
  omega

theorem reduce_shape {f : Shape} (hp : Good p) (hb : Below p f) (hf : f.d = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (hl : p.d-x-y ≤ e) (hu : e ≤ p.d) :
    ∃ q, Good q ∧ Below q f ∧ q.d = e ∧ size p - overlap p q ≤ x ∧ size q - overlap p q ≤ y := by
  let a := min x (p.d-e)
  let b := p.d-e-a
  let q : Shape := ⟨p.k,p.o,p.b+b,p.c+b,e⟩
  let z : Shape := ⟨p.k,p.o,p.b,p.c,p.d-a⟩
  have hr : size z ≤ overlap p q := by
    apply overlap_upper <;> simp only [Below, q, z, a, b] <;> omega
  refine ⟨q, ?_, ?_, rfl, ?_, ?_⟩ <;> simp only [Good, Below, size, q, z, a, b] at * <;> omega

theorem grow_amount {b d f : ℤ} (hb : 0 ≤ b) (hd : b+d ≤ f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : d ≤ e) (h1 : e ≤ d+x+y) (h2 : e ≤ b+d+y)
    (h3 : e ≤ f-b+x) (h4 : e ≤ f) :
    ∃ a, 0 ≤ a ∧ a ≤ b ∧ a ≤ e-d ∧ a ≤ x ∧ e-d-y ≤ a ∧ b-a+e ≤ f := by
  exact ⟨max 0 (max (e-d-y) (b+e-f)), by omega⟩

theorem raise_shape {f : Shape} (hp : Good p) (hb : Below p f) (hf : f.d = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : Window f p x y e) (hs : p.d ≤ e) :
    ∃ q, Good q ∧ Below q f ∧ q.d = e ∧ size p - overlap p q ≤ x ∧ size q - overlap p q ≤ y := by
  obtain ⟨h0, _, h1, h2, h3, h4, h5, h6, h7⟩ := he
  unfold Good at hp
  unfold Below at hb
  obtain ⟨a, ha⟩ := grow_amount (by omega : 0 ≤ p.b) (by omega) hx hy hs h1 h2 h4 h6
  obtain ⟨b, hg⟩ := grow_amount (by omega : 0 ≤ p.c) (by omega) hx hy hs h1 h3 h5 h7
  let q : Shape := ⟨p.k,p.o,p.b-a,p.c-b,e⟩
  let z : Shape := ⟨p.k,p.o,p.b-a,p.c-b,p.d+min a b⟩
  have hr : size z ≤ overlap p q := by
    apply overlap_upper <;> simp only [Below, q, z] <;> omega
  refine ⟨q, ?_, ?_, rfl, ?_, ?_⟩ <;> simp only [Good, Below, size, q, z] at * <;> omega

theorem defect_range (A B C : Submodule K V) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : ℤ) :
    (∃ T, Budget A T x y ∧ defect T B C = e) ↔ Window (frame B C) (profile B C A) x y e := by
  constructor
  · rintro ⟨T, h, rfl⟩
    exact budget_window B C h
  · intro h
    obtain ⟨hp, hb⟩ := profile_fits B C A
    obtain ⟨q, hg, hf, he, h1, h2⟩ := (le_total e (profile B C A).d).elim
      (reduce_shape hp hb rfl hx hy h.1 h.2.1) (raise_shape hp hb rfl hx hy h)
    rw [profile_size] at h1
    obtain ⟨T, ht, g⟩ := (budget_iff A B C q x y).mpr ⟨⟨hg, hf⟩, h1, h2⟩
    exact ⟨T, g, by rw [defect, ht, he]⟩

end Junction
