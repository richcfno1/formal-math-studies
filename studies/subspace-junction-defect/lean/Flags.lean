import Metric


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


def core (i : ℤ) : Shape := ⟨i,0,0,0,0⟩
def outer (i : ℤ) : Shape := ⟨0,i,0,0,0⟩
def left (i : ℤ) : Shape := ⟨0,0,i,0,0⟩
def right (i : ℤ) : Shape := ⟨0,0,0,i,0⟩
def diag (i : ℤ) : Shape := ⟨0,0,0,0,i⟩

def Flag (B C X : Submodule K V) (m : ℤ) (g : ℤ → Shape) (F : ℤ → Submodule K V) : Prop :=
  Monotone F ∧ (∀ i, F i ≤ X) ∧ ∀ i, 0 ≤ i → i ≤ m → profile B C (F i) = g i

theorem flags {X : Submodule K V} {m : ℤ} {g : ℤ → Shape}
    (hm : 0 ≤ m) (hg : ∀ i, 0 ≤ i → Good (g i))
    (ho : ∀ i j, i ≤ j → Below (g i) (g j)) (hx : Below (g m) (profile B C X)) :
    ∃ F, Flag B C X m g F := by
  let t (n : ℕ) := max (m - (n : ℤ)) 0
  have hf (n : ℕ) : Fits B C (g (t n)) := by
    unfold t
    exact ⟨hg _ (le_max_right ..), below_trans (ho _ _ (by omega))
      (below_trans hx (profile_fits _ _ _).2)⟩
  let Fiber (n : ℕ) := {U : Submodule K V // profile B C U = g (t n)}
  have init : Below (g (t 0)) (profile B C X) := by simpa [t, max_eq_left hm] using hx
  obtain ⟨S, hs, he⟩ := restrict_to (hf 0) init
  have next (n : ℕ) (U : Fiber n) : ∃ Z : Fiber (n+1), Z.val ≤ U.val := by
    obtain ⟨Z, hz, ez⟩ := restrict_to (A := U.val) (hf (n+1)) (by
      rw [U.property]
      apply ho
      unfold t
      omega)
    exact ⟨⟨Z, ez⟩, hz⟩
  let chain : ∀ n, Fiber n := Nat.rec (motive := Fiber) ⟨S, he⟩ fun n U => (next n U).choose
  have ant : Antitone (fun n => (chain n).val) :=
    antitone_nat_of_succ_le fun n => (next n (chain n)).choose_spec
  refine ⟨fun i => (chain (m-i).toNat).val, ?_, ?_, ?_⟩
  · exact fun _ _ le => ant (Int.toNat_le_toNat (by omega))
  · intro i
    exact le_trans (ant (Nat.zero_le _)) hs
  · intro i hi him
    have h : t (m-i).toNat = i := by unfold t; omega
    rw [(chain _).property, h]

theorem rk_sup_le (A T : Submodule K V) : rk (A ⊔ T) ≤ rk A + rk T := by
  have := rk_mod A T
  have := rk_nonneg (A ⊓ T)
  omega

theorem assembly {W O L R D : Submodule K V}
    (hw : profile B C W = core p.k) (ho : profile B C O = outer p.o)
    (hl : profile B C L = left p.b) (hr : profile B C R = right p.c)
    (hd : profile B C D = diag p.d) (hg : p.d = 0 ∨ (p.b = 0 ∧ p.c = 0)) :
    profile B C (W ⊔ O ⊔ L ⊔ R ⊔ D) = p := by
  symm
  apply below_eq
  · let U := W ⊔ O ⊔ L ⊔ R ⊔ D
    have hw' := profile_mono B C (show W ≤ U by unfold U; exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have ho' := profile_mono B C (show O ≤ U by unfold U; exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have hl' := profile_mono B C (show L ≤ U by unfold U; exact le_sup_right.trans (le_sup_left.trans le_sup_left))
    have hr' := profile_mono B C (show R ≤ U by unfold U; exact le_sup_right.trans le_sup_left)
    have hd' := profile_mono B C (show D ≤ U by unfold U; exact le_sup_right)
    change Below p (profile B C U)
    simp only [hw, ho, hl, hr, hd, Below, core, outer, left, right, diag] at hw' ho' hl' hr' hd' ⊢
    omega
  · rw [profile_size]
    have := rk_sup_le W O
    have := rk_sup_le (W ⊔ O) L
    have := rk_sup_le (W ⊔ O ⊔ L) R
    have := rk_sup_le (W ⊔ O ⊔ L ⊔ R) D
    have ew := profile_size B C W
    have eo := profile_size B C O
    have el := profile_size B C L
    have er := profile_size B C R
    have ed := profile_size B C D
    simp only [hw, ho, hl, hr, hd, size, core, outer, left, right, diag] at ew eo el er ed ⊢
    omega

theorem joint_span {X L R : Submodule K V} {b c : ℤ}
    (hx : profile B C X = ⟨0,0,b,c,0⟩) (hl : profile B C L = left b)
    (hr : profile B C R = right c) (hLX : L ≤ X) (hRX : R ≤ X) : X ≤ L ⊔ R := by
  suffices hh : rk X ≤ rk (L ⊔ R) by
    unfold rk at hh
    exact (eq_of_le_of_finrank_le (sup_le hLX hRX) (by exact_mod_cast hh)).symm.le
  have h1 := profile_mono B C (le_sup_left : L ≤ L ⊔ R)
  have h2 := profile_mono B C (le_sup_right : R ≤ L ⊔ R)
  have h3 := profile_good B C (L ⊔ R)
  rw [← profile_size B C, ← profile_size B C (L ⊔ R), hx]
  simp only [hl, hr, left, right, Good, Below, size] at h1 h2 h3 ⊢
  omega

end Junction
