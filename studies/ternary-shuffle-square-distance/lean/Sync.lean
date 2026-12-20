import Slots
namespace Twins
variable {u : ℕ → Bool} {s t : Slot} {i j x y : ℕ}

set_option maxHeartbeats 1500000

def live (rev : Bool) : ℕ → Slot → Slot → Bool
  | 0, a, b => pigment a == pigment b
  | k+1, a, b =>
      (pigment a == pigment b) &&
      ([0,1,2] : List ℕ).any fun d =>
        (move rev a d).any fun r =>
          (move rev b (2-d)).any fun z => live rev k r z

theorem palette :
    ∀ a : Slot, (∀ b ∈ move false a 1, pigment b ≠ pigment a) ∧
       (a.val%7=2 ∨ a.val%7=3 → ∀ b ∈ move false a 2, pigment b ≠ pigment a) := by
  decide +kernel

theorem sync :
    ∀ a b : Slot, a.val%7 = 3 → live false 2 a b = true → live true 2 a b = true →
      a = b := by
  decide +kernel

theorem adj_color (u : ℕ → Bool) (i : ℕ) : color u (i+1) ≠ color u i :=
  (palette (slot u i)).1 _ (move_ok (i:=i) (d:=1) (rev:=false) u rfl (by decide))

theorem anchor_jump {j : ℕ} (h : i+1 = anchor j) : color u (i+2) ≠ color u i := by
  have g : (slot u i).val%7 = 2 := by rw [slot_mod]; unfold anchor at h; omega
  exact (palette (slot u i)).2 (.inl g) _ (move_ok (i:=i) (d:=2) (rev:=false) u rfl le_rfl)

theorem anchor_stop {j : ℕ} (h : i = anchor j) : color u (i+2) ≠ color u i := by
  have g : (slot u i).val%7 = 3 := by rw [slot_mod]; unfold anchor at h; omega
  exact (palette (slot u i)).2 (.inr g) _ (move_ok (i:=i) (d:=2) (rev:=false) u rfl le_rfl)

theorem anchor_before {j : ℕ} (h : i+2 = anchor j) : color u (i+2) ≠ color u i := by
  have g : (slot u i).val%7 = 1 := by rw [slot_mod]; unfold anchor at h; omega
  have t : ∀ a : Slot, a.val%7=1 → ∀ b ∈ move false a 2, pigment b ≠ pigment a := by
    decide +kernel
  exact t _ g _ (move_ok (i:=i) (d:=2) (rev:=false) u rfl le_rfl)

theorem live_more {rev : Bool} {k d : ℕ} (c : color u i = color u j)
    (a : Step rev i x d) (b : Step rev j y (2-d)) (D : d≤2)
    (h : live rev k (slot u x) (slot u y)) : live rev (k+1) (slot u i) (slot u j) := by
  rw [live,Bool.and_eq_true,beq_iff_eq,List.any_eq_true]
  refine ⟨c,d,by simp; omega,List.any_eq_true.mpr ⟨_,move_ok u a D,?_⟩⟩
  exact List.any_eq_true.mpr ⟨_,move_ok u b (by omega),h⟩

theorem forward {k : ℕ} (c : color u i = color u j)
    (a : i≤x) (b : j≤y) (e : x+y = i+j+2)
    (h : live false k (slot u x) (slot u y)) : live false (k+1) (slot u i) (slot u j) := by
  exact live_more (d:=x-i) c (by simp [Step]; omega) (by simp [Step]; omega) (by omega) h

theorem backward {k : ℕ} (c : color u i = color u j)
    (a : x≤i) (b : y≤j) (e : i+j = x+y+2)
    (h : live true k (slot u x) (slot u y)) : live true (k+1) (slot u i) (slot u j) := by
  exact live_more (d:=i-x) c (by simp [Step]; omega) (by simp [Step]; omega) (by omega) h

end Twins
