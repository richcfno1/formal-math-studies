import Contacts

/-! A one-step increase in failure tolerance can relocate the entire optimum. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Opt (W : J → Finset ℕ) (b : ℕ) (H : Finset ℕ) : Prop :=
  Robust W H b ∧ ∀ Z, Robust W Z b → H.card ≤ Z.card

theorem seven (k : ℕ) :
    Robust (chain k) H 7 ↔ Cover (2*k+1) 1 k H := by
  rw [chain_test (by decide)]
  constructor
  · intro h i lo hi
    exact h ⟨i,by omega⟩ (by simp only [chain,size_segment]; split_ifs <;> omega)
  intro h j small
  simp only [chain,size_segment] at small
  split_ifs at small <;> exact h j.val (by omega) (by omega)

theorem eight (k : ℕ) :
    Robust (chain k) H 8 ↔ Cover (2*k+1) 0 (k+1) H := by
  rw [chain_test (by decide)]
  constructor
  · intro h i _ hi
    exact h ⟨i,by omega⟩ (by simp only [chain,size_segment]; split_ifs <;> omega)
  exact fun h j _ => h j.val (by omega) (by omega)

theorem seven_opt (k : ℕ) : Opt (chain k) 7 H ↔ H = pins 1 k := by
  have h : Robust (chain k) (pins 1 k) 7 := (seven k).mpr (pins_cover _ _ _)
  constructor
  · intro v
    exact cover_unique ((seven k).mp v.1) (by omega) ((v.2 _ h).trans_eq (pin_size ..))
  rintro rfl
  exact ⟨h,fun _ e => (pin_size ..).trans_le (cover_bound ((seven k).mp e) (by omega))⟩

theorem eight_opt (k : ℕ) : Opt (chain k) 8 H ↔ H = pins 0 (k+1) := by
  have h : Robust (chain k) (pins 0 (k+1)) 8 := (eight k).mpr (pins_cover _ _ _)
  constructor
  · intro v
    exact cover_unique ((eight k).mp v.1) (by omega) ((v.2 _ h).trans_eq (pin_size ..))
  rintro rfl
  exact ⟨h,fun _ e => (pin_size ..).trans_le (cover_bound ((eight k).mp e) (by omega))⟩

theorem relocation (k : ℕ) :
    ∃ A B, (∀ H, Opt (chain k) 7 H ↔ H = A) ∧ (∀ H, Opt (chain k) 8 H ↔ H = B) ∧
      A.card = k ∧ B.card = k+1 ∧ Disjoint A B := by
  refine ⟨_,_,fun _ => seven_opt k,fun _ => eight_opt k,pin_size ..,pin_size ..,?_⟩
  refine disjoint_left.mpr fun t a c => ?_
  obtain ⟨r,_,e⟩ := pin_mem.mp a
  obtain ⟨s,_,d⟩ := pin_mem.mp c
  omega

end Outage
