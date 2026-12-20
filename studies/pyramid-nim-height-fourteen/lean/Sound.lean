import Lines

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def Upper (n g t : ℕ) := ∀ x, t.testBit x ↔ Valid n x ∧ g ≤ grundy (board n x)
def Layer (n g c : ℕ) := ∀ x, c.testBit x ↔ Valid n x ∧ g = grundy (board n x)

variable {n g t c x : ℕ}

theorem upper_zero (n : ℕ) : Upper n 0 (valid (2*n) n) := by
  intro x
  rw [valid_iff]
  simp [Valid]

theorem xor_and (a b : Bool) : (a ^^ (a && b)) = true ↔ a = true ∧ ¬ b = true := by
  cases a <;> cases b <;> decide

theorem is_layer (hu : Upper n g t) (h : c = t ^^^ (t &&& pre (2*n) c)) :
    Layer n g c := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have eq : c.testBit x ↔ (Valid n x ∧ g ≤ grundy (board n x)) ∧
        ¬ (pre (2*n) c).testBit x := by
      conv => lhs; rw [h,Nat.testBit_xor,Nat.testBit_and]
      rw [xor_and,hu]
    rw [eq]
    constructor
    · rintro ⟨⟨hx,hg⟩,hh⟩
      refine ⟨hx,Nat.le_antisymm hg (Nat.le_of_not_lt ?_)⟩
      intro gt
      obtain ⟨E,hE,e⟩ := option_of_lt gt
      obtain ⟨y,hy,hv,rfl⟩ := (move_code hx).mp hE
      apply hh
      apply (pre_iff hx.1).mpr
      refine ⟨y,hy,?_⟩
      obtain ⟨b,m,_,hm⟩ := hy
      exact (ih y (trace_lt hm)).mpr ⟨hv,e.symm⟩
    · rintro ⟨hx,he⟩
      refine ⟨⟨hx,he.le⟩,?_⟩
      intro hh
      obtain ⟨y,hy,hc⟩ := (pre_iff hx.1).mp hh
      obtain ⟨b,m,hm,ht⟩ := hy
      obtain ⟨hv,hy'⟩ := (ih y (trace_lt ht)).mp hc
      apply grundy_ne ((move_code hx).mpr ⟨y,⟨b,m,hm,ht⟩,hv,rfl⟩)
      exact he.symm.trans hy'

theorem upper_step (hu : Upper n g t) (hl : Layer n g c) :
    Upper n (g+1) (t ^^^ c) := by
  intro x
  rw [Nat.testBit_xor]
  have a := hu x
  have b := hl x
  by_cases hv : Valid n x <;> cases h : t.testBit x <;> cases e : c.testBit x <;> simp [h,e,hv] at a b ⊢ <;> omega

end
end Pyramid
