import Information
import TwoByTwo
import GlobalMonge

/-! Statements in terms of observed optimal values, without assuming that
the oracle has computed any particular optimizer or dual potentials. -/
namespace Monge

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ}
    {C D : Grid n m} {z : Cut n m → ℝ}

def Observed (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (C : Grid n m)
    (z : Cut n m → ℝ) : Prop :=
  ∀ x, IsLeast {u | ∃ P, Plan a b P ∧ h ≤ P (target a b x).1 (target a b x).2 ∧
    cost C P - cost C (north a b) = u} (z x)

theorem observed_iff (hb : Balanced a b) (ha : Admissible a b h) (hc : IsMonge C) :
    Observed a b h C z ↔ samples a b h (bend C) = z := by
  constructor
  · exact fun ho => funext fun x => (signal_exact hb ha hc _ _).unique (ho x)
  · rintro rfl x
    exact signal_exact hb ha hc _ _

theorem inverse_iff (hb : Balanced a b) (ha : Admissible a b h)
    (hc : IsMonge C) (hd : IsMonge D) :
    (∃ z, Observed a b h C z ∧ Observed a b h D z) ↔ SameCost C D := by
  rw [← compressed_inverse ha]
  simp only [observed_iff hb ha hc, observed_iff hb ha hd]
  exact ⟨fun ⟨_,e,f⟩ => e.trans f.symm, fun e => ⟨_,e,rfl⟩⟩

theorem target_injective (ha : Admissible a b h) : Function.Injective (target a b) := by
  intro x y he
  by_contra hne
  obtain ⟨w,hw,_⟩ := signed_solution ha (fun t => if x = t then 1 else 0)
  have hz : samples a b h w x = samples a b h w y := by unfold samples; rw [he]
  simp [hw,hne] at hz

/-- The signed solution is a certificate of consistency exactly when
every coordinate is nonnegative. -/
theorem consistency (hb : Balanced a b) (ha : Admissible a b h)
    {w : Cut n m → ℝ} (hw : samples a b h w = z) :
    (∃ C, IsMonge C ∧ Observed a b h C z) ↔ ∀ x, 0 ≤ w x := by
  constructor
  · rintro ⟨C,hc,ho⟩
    have he := samples_injective ha (((observed_iff hb ha hc).mp ho).trans hw.symm)
    rw [← he]
    exact hc
  · intro hn
    have hc : IsMonge (encode w) := by unfold IsMonge; rw [bend_encode]; exact hn
    exact ⟨_,hc,(observed_iff hb ha hc).mpr (by rw [bend_encode, hw])⟩

theorem design_size (n m : ℕ) : Fintype.card (Cut n m) = n*m := by
  simp [Cut]

end Monge
