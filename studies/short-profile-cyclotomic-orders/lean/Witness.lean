import Table

noncomputable section
namespace Profile
open Polynomial Finset


theorem index_lt (n : ℕ) : index n<270 := by unfold index;split <;> omega

theorem index_add (n h : ℕ) : index (index n+h)=index (n+h) := by
  unfold index
  split_ifs <;> omega

theorem index_mod (n : ℕ) : index n%18=n%18 ∧ index n%9=n%9 := by
  unfold index;split <;> omega

theorem row_reduce (n h j j' : ℕ) (he : j%18=j'%18) :
    row (index n+h) j=row (n+h) j' := by
  unfold row
  rw [index_add,he]

theorem row_direct (n j j' : ℕ) (he : j%18=j'%18) :
    row (index n) j=row n j' := row_reduce n 0 j j' he

theorem row_step (n j : ℕ) : checkStep n j := by
  have he := step_table ⟨index n,index_lt n⟩ ⟨j%18,Nat.mod_lt _ (by decide)⟩
  have hm := (index_mod n).1
  change checkStep (index n) (j%18) at he
  unfold checkStep at *
  rw [row_reduce n 3 _ j (by omega),row_reduce n 2 _ j (by omega),
    row_reduce n 2 _ (j+(n+3)) (by omega),row_direct n _ (j+(n+3)) (by omega),
    row_reduce n 2 _ (j+2*(n+3)) (by omega),row_direct n _ (j+2*(n+3)) (by omega)] at he
  exact he

def witnesses : Array ℕ := #[0,0,1,0,0,0,0,4,0,0,1,3,0,0,0,0,0,1,1,5,2,1,1,1,1,1,0,0,0,1,0,0,1,0,2,0,0,1,2,0,0,0,0,1,0,0,0,1,0,0,4,0,2,1,1,0,1,1,1,0,1,0,2,2,0,1,2,5,0,2,1,0,0,1,3,0,0,0,0,0,1,1,5,2,1,1,1,1,0,0,0,0,1,0,0,1,0,2,0,0,1,2,0,0,0,0,0,0,0,0,1,0,0,4,0,0,1,1,0,1,1,1,0,1,1,2,2,0,1,2,5,0,2,4,0,0,1,3,0,0,0,0,0,1,1,5,2,1,1,1,1,1,0,0,0,1,0,0,1,0,2,0,0,1,2,0,0,0,0,1,0,0,0,1,0,0,4,0,2,1,1,0,1,1,1,0,1,0,2,2,0,1,2,5,0,2,1,0,0,1,3,0,0,0,0,0,1,1,5,2,1,1,1,1,0,0,0,0,1,0,0,1,0,2,0,0,1,2,0,0,0,0,0,0,0,0,1,0,0,4,0,0,1,1,0,1,1,1,0,1,1,2,2,0,1,2,5,0,2,4,0,0,1,3,0,0,0,0,0,1]
def changes : Array ℕ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def bitTest (n j : ℕ) := row n j+row n (j+3)+row n (j+9)+row n (j+12)

def signal (n j : ℕ) : Prop :=
  if n%9=7 then row n j+row n (j+6)≠0 else bitTest n j≠0

instance (n j : ℕ) : Decidable (signal n j) := by unfold signal;infer_instance

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem signals : ∀ n : Fin 270, signal n witnesses[n.val]! := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem shifts : ∀ n : Fin 270, n.val%9=0 →
    bitTest n changes[n.val]! ≠ bitTest (n.val+9) changes[n.val]! := by decide +kernel

theorem bit_reduce (n h j : ℕ) : bitTest (index n+h) j=bitTest (n+h) j := by
  unfold bitTest
  rw [row_reduce n h _ _ rfl,row_reduce n h _ (j+3) rfl,
    row_reduce n h _ (j+9) rfl,row_reduce n h _ (j+12) rfl]

theorem bit_direct (n j : ℕ) : bitTest (index n) j=bitTest n j := bit_reduce n 0 j

theorem signal_exists (n : ℕ) : ∃ j, signal n j := by
  refine ⟨witnesses[index n]!,?_⟩
  have hs := signals ⟨index n,index_lt n⟩
  change signal (index n) witnesses[index n]! at hs
  unfold signal at *
  rw [(index_mod n).2,row_direct n _ _ rfl,row_direct n _ _ rfl,
    bit_direct n] at hs
  exact hs

theorem change_exists (n : ℕ) (h : n%9=0) :
    ∃ j, bitTest n j≠bitTest (n+9) j := by
  refine ⟨changes[index n]!,?_⟩
  have hs := shifts ⟨index n,index_lt n⟩ ((index_mod n).2.trans h)
  change bitTest (index n) changes[index n]!≠bitTest (index n+9) changes[index n]! at hs
  rw [bit_direct n,bit_reduce n 9] at hs
  exact hs

end Profile
