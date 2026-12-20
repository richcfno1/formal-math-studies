import Lower
open Finset
namespace OddGrids
noncomputable section

def bonus (w h : ℤ) : ℤ :=
  ⌊((w:ℝ) - 2*h + 2*Real.sqrt ((h:ℝ)^2-(h:ℝ)*w+(w:ℝ)^2))/3⌋

def T (w h : ℤ) := (2*h-1)*w+bonus w h

theorem bonus_iff {w h k : ℤ} (hw : 0 < w) (hh : w ≤ h) (hk : 0 ≤ k) :
    k ≤ bonus w h ↔ Fits w h (w-k) := by
  unfold bonus Fits
  rw [Int.le_floor]
  have e : 0 < (w:ℝ) := by exact_mod_cast hw
  have g : (w:ℝ) ≤ h := by exact_mod_cast hh
  have z : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  let a : ℝ := (h:ℝ)^2-(h:ℝ)*w+(w:ℝ)^2
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [sq_nonneg ((h:ℝ)-w)]
  have t : (3*(k:ℝ)+2*h-w)^2 ≤ (2*Real.sqrt a)^2 ↔
      4*((w:ℝ)-(w-k))*(h-(w-k)) ≤ ((w:ℝ)-k)^2 := by
    rw [mul_pow, Real.sq_sqrt ha]
    dsimp [a]
    constructor <;> intro u <;> linarith
  have v : 0 ≤ 3*(k:ℝ)+2*h-w := by linarith
  have q : 0 ≤ 2*Real.sqrt a := by positivity
  rw [sq_le_sq₀ v q] at t
  constructor
  · intro e'
    have u := t.mp (by unfold a; linarith)
    exact_mod_cast u
  · intro e'
    have u := t.mpr (by exact_mod_cast e')
    unfold a at u
    linarith

def Maximum (w h n : ℤ) : Prop :=
  (∀ S, Selection w h S → (S.card : ℤ) ≤ n) ∧
  ∃ S, Selection w h S ∧ (S.card : ℤ)=n

theorem optimum {w h : ℤ} (hw : 0 < w) (hh : w ≤ h) :
    (∀ S, Selection w h S → (S.card : ℤ) ≤ T w h) ∧
    ∃ S, Braided w h (w-bonus w h) S ∧ (S.card : ℤ) = T w h := by
  have h0 : 0<h := by omega
  have b0 : 0 ≤ bonus w h :=
    (bonus_iff hw hh le_rfl).mpr (by unfold Fits; simp [sq_nonneg])
  have f := (bonus_iff hw hh b0).mp le_rfl
  have bw : bonus w h ≤ w := by
    by_contra! u
    unfold Fits at f
    nlinarith [mul_nonneg (show 0 ≤ bonus w h by omega) (show 0 ≤ h-w by omega),
      mul_nonneg (show 0 ≤ (bonus w h)-w by omega) hw.le,sq_pos_of_pos hw]
  constructor
  · intro S sel
    obtain ⟨p,_,hp,he,ct⟩ := areaBound hw h0 sel
    have m : w-p ≤ bonus w h := (bonus_iff hw hh (by omega)).mpr (by simpa using he)
    unfold T
    linarith
  · obtain ⟨S,hs,j⟩ := construct hw h0 (by omega) (by omega) (by omega) f
    exact ⟨S,hs,j.trans (by unfold T; ring)⟩

theorem oddRectangles {w h : ℤ} (hw : 0 < w) (hh : w ≤ h) :
    Maximum w h (T w h) := by
  obtain ⟨u,S,e,k⟩ := optimum hw hh
  exact ⟨u,S,e.1,k⟩

end
end OddGrids
