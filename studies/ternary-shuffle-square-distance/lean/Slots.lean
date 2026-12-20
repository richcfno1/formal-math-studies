import Codes
namespace Twins
abbrev Slot := Fin 14

/-- The two code blocks are 0102101 and 0120121. -/
def pigment (s : Slot) : Fin 3 :=
  if s.val = 3 ∨ s.val = 9 ∨ s.val = 12 then 2
  else if s.val = 1 ∨ s.val = 4 ∨ s.val = 6 ∨ s.val = 8 ∨ s.val = 11 ∨ s.val = 13
  then 1 else 0

def slot (u : ℕ → Bool) (i : ℕ) : Slot :=
  if u (i/7) then ⟨i%7+7,by omega⟩ else ⟨i%7,by omega⟩

def color (u : ℕ → Bool) (i : ℕ) : Fin 3 := pigment (slot u i)
def anchor (i : ℕ) := 7*i+3

theorem slot_mod (u : ℕ → Bool) (i : ℕ) : (slot u i).val % 7 = i%7 := by
  unfold slot
  split <;> simp

theorem slot_bit (u : ℕ → Bool) (i : ℕ) : (slot u i).val ≥ 7 ↔ u (i/7) = true := by
  unfold slot
  split <;> simp_all
  omega

theorem anchor_eq {u : ℕ → Bool} {x y i : ℕ} (hx : x = anchor i)
    (e : slot u x = slot u y) :
    y = anchor (y/7) ∧ u i = u (y/7) := by
  have d := slot_mod u x
  rw [e,slot_mod] at d
  unfold anchor at *
  refine ⟨by omega,?_⟩
  have h := slot_bit u x
  rw [e,slot_bit,show x/7=i by omega] at h
  exact Bool.eq_iff_iff.mpr h.symm

/-- Possible destinations of a walk of length 0, 1 or 2.
When crossing a boundary, either next block may occur. -/
def move (rev : Bool) (s : Slot) (d : ℕ) : List Slot :=
  let a := s.val%7
  let b := if rev then (a+7-d)%7 else (a+d)%7
  if (if rev then decide (a<d) else decide (7≤a+d)) then
    [⟨b,by dsimp [b]; split <;> omega⟩,⟨b+7,by dsimp [b]; split <;> omega⟩]
  else
    [⟨b + (if s.val<7 then 0 else 7),by dsimp [b]; split <;> split <;> omega⟩]

def Step (rev : Bool) (i j d : ℕ) := if rev then j+d=i else i+d=j

theorem move_ok {i j d : ℕ} {rev : Bool} (u : ℕ → Bool)
    (h : Step rev i j d) (h' : d ≤ 2) : slot u j ∈ move rev (slot u i) d := by
  have t := slot_bit u i
  have v := slot_bit u j
  have w := slot_mod u j
  have g : i/7 = j/7 → ((slot u i).val ≥ 7 ↔ (slot u j).val ≥ 7) := by
    intro r
    rw [t,v,r]
  cases rev <;> simp only [Step,Bool.false_eq_true,ite_false,ite_true] at h
  · unfold move
    simp only [slot_mod,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
      omega
    · simp only [List.mem_singleton,Fin.ext_iff]
      split <;> omega
  · unfold move
    simp only [slot_mod,ite_true,decide_eq_true_eq]
    split
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
      omega
    · simp only [List.mem_singleton,Fin.ext_iff]
      split <;> omega

end Twins
