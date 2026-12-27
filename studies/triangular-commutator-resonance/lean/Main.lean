import Palette
import Ends

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

def Exterior (a b : I → F) (M : (I → F) × X →ₗ[F] (I → F) × Y) : Prop :=
  ∃ A B, Diag a A ∧ Diag b B ∧ Completed A.mulVecLin B.mulVecLin M

def AvoidZero (a b : I → F) : Prop := ∀ i, a i ≠ 0 ∨ b i ≠ 0

variable [FiniteDimensional F X] [FiniteDimensional F Y]

/-- The middle diagonal pair never matches the common exterior pair
(normalized to zero), and separates every comparable pair in the middle. -/
theorem exterior_image (hs : Separate a b) (h0 : AvoidZero a b)
    (M : (I → F) × X →ₗ[F] (I → F) × Y) :
    Exterior a b M ↔
    (∃ Z, Strict Z ∧ Z.mulVecLin = inner M) ∧ rk M ≤ leftRank M + topRank M := by
  have aux (A B : Matrix I I F) (ha : Diag a A) (hb : Diag b B) :
      Completed A.mulVecLin B.mulVecLin M ↔
      (A*B-B*A).mulVecLin = inner M ∧ rk M ≤ leftRank M + topRank M := by
    have h (i : I) : A i i ≠ 0 ∨ B i i ≠ 0 := by rw [ha.2,hb.2]; exact h0 i
    rw [transverse_image (stack_injective ha.1 hb.1 h) (row_surjective ha.1 hb.1 h),
      bracket_matrix]
  constructor
  · rintro ⟨A,B,ha,hb,h⟩
    obtain ⟨he,hg⟩ := (aux A B ha hb).mp h
    exact ⟨⟨_,strict_comm ha.1 hb.1,he⟩,hg⟩
  · rintro ⟨⟨Z,hZ,he⟩,hg⟩
    obtain ⟨A,B,ha,hb,ht⟩ := onto_iff.mpr hs Z hZ
    exact ⟨A,B,ha,hb,(aux A B ha hb).mpr ⟨by rw [ht,he],hg⟩⟩

theorem pure_obstruction (hs : Separate a b) (h0 : AvoidZero a b)
    (C : X →ₗ[F] Y) :
    Exterior a b (pureCorner F (I → F) C) ↔ rk C = 0 := by
  obtain ⟨he,h1,h2⟩ := pure_ranks (U := I → F) C
  rw [exterior_image hs h0,he,h1,h2,pure_rank,zero_add,Nat.le_zero]
  exact and_iff_right ⟨0,fun _ _ _ => rfl,by ext; simp⟩

end Pinned
