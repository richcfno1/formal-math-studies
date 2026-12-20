import Common
open Finset Polynomial
noncomputable section
namespace Jacob

abbrev Grid := ℤ → ℤ → ℚ

def pad (u : ℕ → ℕ → ℚ) : Grid := fun i j =>
  if 0 ≤ i ∧ 0 ≤ j then u i.toNat j.toNat else 0

theorem pad_nonneg (u : ℕ → ℕ → ℚ) (i j : ℕ) : pad u i j = u i j := by simp [pad]
theorem pad_neg (u : ℕ → ℕ → ℚ) {i j : ℤ} (h : i < 0 ∨ j < 0) : pad u i j = 0 := by
  simp [pad,show ¬(0 ≤ i ∧ 0 ≤ j) by omega]

def delta (i j : ℤ) : ℚ := if i=0 ∧ j=0 then 1 else 0

def denom (M : Grid) (i j : ℤ) :=
  M i j - M (i-3) j - 3*M (i-1) (j-1) - M i (j-3)

def Expansion (u : ℕ → ℕ → ℚ) : Prop :=
  ∀ i j : ℤ, denom (pad u) i j = delta i j

theorem pascal (i j : ℤ) :
    pad pas i j - pad pas (i-1) j - pad pas i (j-1) = delta i j := by
  by_cases h : i<0 ∨ j<0
  · rw [pad_neg _ h,pad_neg _ (by omega),pad_neg _ (by omega)]
    simp [delta,show ¬(i=0 ∧ j=0) by omega]
  obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
  cases u <;> cases v
  · norm_num [delta,pad,pas]
  · simp [delta,pad,pas]; split_ifs <;> first | norm_num; done | omega
  · simp [delta,pad,pas]; split_ifs <;> first | norm_num; done | omega
  · rename_i u v
    rw [show ((u+1:ℕ):ℤ)-1=↑u by omega,show ((v+1:ℕ):ℤ)-1=↑v by omega,delta,ite_eq_right (by omega)]
    rw [pad_nonneg,pad_nonneg,pad_nonneg]
    simp only [pas,show u+1+(v+1)=u+(v+1)+1 by omega,Nat.choose_succ_succ,
      show u+1+v=u+(v+1) by omega,Nat.cast_add]
    ring

theorem pasDen (i j : ℤ) :
    denom (pad pas) i j = delta i j + delta (i-1) j + delta i (j-1) +
      delta (i-2) j - delta (i-1) (j-1) + delta i (j-2) := by
  rw [←pascal,←pascal,←pascal,←pascal,←pascal,←pascal]
  simp only [denom,show i-1-1=i-2 by omega,show j-1-1=j-2 by omega,
    show i-2-1=i-3 by omega,show j-2-1=j-3 by omega]
  ring

def masked (i j : ℤ) : ℚ := if i%3=j%3 then pad pas i j else 0

theorem maskedDen (i j : ℤ) :
    denom masked i j = delta i j - delta (i-1) (j-1) := by
  by_cases h : i%3=j%3
  · have e : denom masked i j = denom (pad pas) i j := by
      simp [denom,masked,h,show (i-3)%3=j%3 by omega,
        show (i-1)%3=(j-1)%3 by omega]
    rw [e,pasDen]
    have a : delta (i-1) j=0 := ite_eq_right (by omega)
    have b : delta i (j-1)=0 := ite_eq_right (by omega)
    have c : delta (i-2) j=0 := ite_eq_right (by omega)
    have d : delta i (j-2)=0 := ite_eq_right (by omega)
    simp [a,b,c,d]
  · simp [denom,masked,h,
      show (i-1)%3≠(j-1)%3 by omega,delta,show ¬(i=0 ∧ j=0) by omega,
      show ¬(i-1=0 ∧ j-1=0) by omega]

end Jacob
