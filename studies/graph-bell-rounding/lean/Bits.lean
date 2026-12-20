import Step

open Finset
namespace GraphBell
noncomputable section
variable {n k : ℕ}

def bit (f : Leader n k) (d : ℕ) : Bool :=
  if h : d < n then decide (f.val ⟨d,h⟩ = ⟨d,h⟩) else false

theorem isOn (f : Leader n k) (d : ℕ) :
    bit f d = true ↔ ∃ h : d < n, f.val ⟨d,h⟩ = ⟨d,h⟩ := by
  unfold bit
  split <;> simp_all

theorem nextBit (f : Leader n k) (o : Option (Slot f)) (d : ℕ) :
    bit (put f o) (d+1) = bit f d := by
  by_cases h : d < n
  · have h' := Nat.succ_lt_succ h
    simp only [bit, dite_eq_left h', dite_eq_left h]
    change decide ((put f o).val (Fin.succ ⟨d,h⟩) = (Fin.succ ⟨d,h⟩)) = _
    rw [putSucc]
    simp only [Fin.succ_inj]
  · simp [bit,h]

@[simp] theorem leftOn (f : Leader n k) : bit (put f none) 0 = true := by
  simp [bit,first]

@[simp] theorem leftOff (f : Leader n k) (i : Slot f) : bit (put f (some i)) 0 = false := by
  simp [bit,first]

def readSlots (f : Leader n k) : Slot f ≃ {d : Fin k // bit f d.val = true} where
  toFun i := ⟨⟨i.val.val,i.property.1⟩,(isOn f _).mpr ⟨i.val.isLt,i.property.2⟩⟩
  invFun d := ⟨⟨d.val.val,((isOn f _).mp d.property).choose⟩,d.val.isLt,
      ((isOn f _).mp d.property).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

def wt (a : Bool) : ℝ := if a then 1 else 0

theorem slots (f : Leader n k) :
    (Fintype.card (Slot f) : ℝ) = ∑ d : Fin k, wt (bit f d.val) := by
  rw [Fintype.card_congr (readSlots f),Fintype.card_subtype]
  exact (sum_boole (fun d : Fin k => bit f d.val = true) _).symm

theorem three (f : Leader n 3) :
    (Fintype.card (Slot f) : ℝ) = wt (bit f 0) + wt (bit f 1) + wt (bit f 2) := by
  rw [slots]
  simp [Fin.sum_univ_succ,add_assoc]

end
end GraphBell
