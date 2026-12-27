import Identification

/-! Sharpness of the reserve loss and of the number of independently
adjustable floors in the observation protocol. -/

namespace Rent
open Finset

def around (i j : Fin 3) : ℤ :=
  if i = j then 0 else if j = i + 1 then 1 else 2

def reverseArc (i j : Fin 3) := around j i

theorem around_closed : Closed around :=
  ⟨by decide, by decide⟩

theorem reverse_closed : Closed reverseArc :=
  ⟨by decide, by decide⟩

theorem one_blind (i : Fin 3) (h : ℤ) (hh : 0 ≤ h) :
    response around 0 (ask i h) = response reverseArc 0 (ask i h) := by
  have ha : Supports around 0 := by unfold Supports; decide
  have hb : Supports reverseArc 0 := by unfold Supports; decide
  have hda : ∀ i j, slack around 0 i j ≤ 2 := by decide
  have hdb : ∀ i j, slack reverseArc 0 i j ≤ 2 := by decide
  have he : ∀ i : Fin 3, ∀ t : Fin 3,
      multiplicity around 0 i t.val = multiplicity reverseArc 0 i t.val := by decide
  rw [single_response around_closed ha i h hh,single_response reverse_closed hb i h hh,
    ← unary_group ha hda, ← unary_group hb hdb]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  have h' := he i ⟨t.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hl] at h'
  rw [h']

theorem two_see :
    response around 0 (paired 0 1 2) = response around 0 (ask 0 2) ∧
    response reverseArc 0 (paired 0 1 2) ≠ response reverseArc 0 (ask 0 2) := by
  have ha : Supports around 0 := by unfold Supports; decide
  have hb : Supports reverseArc 0 := by unfold Supports; decide
  rw [ne_eq,free_probe around_closed ha _ _ _ (by decide),free_probe reverse_closed hb _ _ _ (by decide)]
  decide

variable {V : Type} [Fintype V] [DecidableEq V]

def flat (r : ℤ) (i j : V) : ℤ := if i = j then r else 0

omit [Fintype V] in
theorem flat_margin (r : ℤ) (i j : V) : margin (flat r) r i j = 0 := by
  by_cases h : i = j <;> simp [h,margin,flat]

/-- For every positive reserve and at least two rooms, total one separates the
rational optimum from the integer optimum. -/
theorem discount_sharp (hn : 2 ≤ Fintype.card V) {r : ℤ} (hr : 1 ≤ r) :
    Fractional (margin (flat (V := V) r) r) 0 1 1 ∧
    ¬ Integral (margin (flat (V := V) r) r) 0 1 1 ∧
    ∃ x, Robust (flat (V := V) r) (r-1) x ∧ Inside 0 1 x ∧ total x = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hf : Fractional (margin (flat (V := V) r) r) 0 1 1 := by
    refine ⟨Fintype.card V,1,by omega,?_,⟨?_,?_⟩,?_⟩
    · intro i j
      simp [flat_margin]
    · intro i
      simp [scale]
    · intro i
      simp [scale]
      omega
    · simp [total]
  refine ⟨hf,?_,robust_discount (by omega) (flat r) le_rfl (by simpa using hf)⟩
  rintro ⟨x,hx,hi,ht⟩
  obtain ⟨u⟩ := ‹Nonempty V›
  have he (i : V) : x i = x u := by
    have hl := hx i u
    have hu := hx u i
    rw [flat_margin] at hl hu
    omega
  have hx' : x = fun _ => x u := funext he
  rw [hx',total,sum_const,card_univ,nsmul_eq_mul] at ht
  have h₁ : 0 ≤ x u := hi.1 u
  have h₂ : x u ≤ 1 := hi.2 u
  have hh : x u = 0 ∨ x u = 1 := by omega
  rcases hh with h|h <;> rw [h] at ht <;> simp at ht
  omega

end Rent
