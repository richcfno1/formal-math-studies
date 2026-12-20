import Intermediate.IGridTokenAnchor
import Intermediate.IGridSeam

/-! Recover the anchor data directly by comparing letters A positions
apart. The initial permutation of each batch need only be injective. -/
namespace IGrid

def compareBit {α : Type} [DecidableEq α] (A : Nat) (W : Nat → α) (i : Nat) :=
  decide (W i ≠ W (i+A))

variable {m A h B i p t : Nat} {batch : Nat → Nat} {mask : Nat → Nat → Bool}
  {α : Type} [DecidableEq α] {W : Nat → α} {P : Nat → Nat → α}

theorem slot_step {r x : Nat} (sh : Grid.Shape m A h) (hr : r+1 < h) (hx : x<A) :
    slot A h r x ≠ slot A h (r+1) x ↔ x%2=0 := by
  have := Grid.slot_range sh (show r < h by omega) hx
  have := Grid.slot_range sh hr hx
  have := sh.left
  have := sh.right
  have := sh.low
  unfold slot
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with even | odd
  · omega
  · rw [Grid.slot_odd odd,Grid.slot_odd odd]
    omega

theorem slot_end {x : Nat} (sh : Grid.Shape m A h) (hx : x < A) :
    slot A h (h-1) x = if x%2=1 then x else if x=0 then A else x-2 := by
  have := sh.left
  have := sh.right
  have := sh.low
  have := Grid.slot_range sh (show h-1 < h by omega) hx
  unfold slot
  split
  · rw [Grid.slot_odd (by assumption)]
    omega
  · have := sh.min
    split <;> omega

theorem slot_bits (sh : Grid.Shape m A h) (mask : Nat → Nat → Bool) (k x : Nat) (hx : x<A) :
    decide (slot A h (h-1) x ≠ (if mask k (x/6) then spin m x else x)) = bits m mask k x := by
  rw [slot_end sh hx]
  have := sh.min
  have := sh.low
  unfold bits
  cases mask k (x/6) <;>
    simp only [Bool.false_eq_true, and_false, and_true,ite_false,ite_true]
  · repeat' first | (simp only [decide_eq_decide];omega) | split
  · unfold spin
    repeat' first | (simp only [decide_eq_decide];omega) | split

theorem readAlign
    (sh : Grid.Shape m A h) (hb : B = A*h)
    (zero : batch 0=0)
    (step : ∀ k, batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1)
    (top : ∀ k, mask k (m-1)=true)
    (outside : ∀ k l j, m≤j → mask k j = mask l j)
    (inj : ∀ k x y, x≤A → y≤A → P k x=P k y → x=y)
    (read : ∀ k j, 6≤j → j<B → W (batch k+j) = P k (slot A h (j/A) (A-1-j%A)))
    (next : ∀ k x, x<A →
      W (batch k+B+(A-1-x)) = P k (if mask k (x/6) then spin m x else x))
    (he : ∀ j, j<t → W (i+j)=W (i+p+j)) :
    ∀ k, i+2*A ≤ anchor batch B (reach m A) k → anchor batch B (reach m A) k+3*A < i+t →
      ∃ l, anchor batch B (reach m A) k+p=anchor batch B (reach m A) l ∧ mask k=mask l := by
  have := sh.low
  have := sh.min
  have := sh.left
  have hA : 0 < A := by omega
  have hh : 14 ≤ h := by omega
  have room : 14*A ≤ B := by rw [hb,Nat.mul_comm 14];exact Nat.mul_le_mul_left A hh
  have cancel (k x y : Nat) (hx : x ≤ A) (hy : y ≤ A) :
      decide (P k x ≠ P k y) = decide (x ≠ y) := by
    apply decide_eq_decide.mpr
    exact not_congr ⟨inj _ _ _ hx hy,congrArg (P k)⟩
  apply anchorAlign (u:=compareBit A W) (by omega) hh hb sh.low sh.high zero step top outside
  · intro k j hj lt
    have hr : j/A+1 < h := by
      rw [←Nat.add_div_right j hA,Nat.div_lt_iff_lt_mul hA,Nat.mul_comm h,←hb]
      exact lt
    rw [compareBit,Nat.add_assoc,read _ _ hj (by omega),read _ _ (by omega) lt,
      Nat.add_div_right j hA,Nat.add_mod_right,
      cancel k (slot A h (j/A) (A-1-j%A)) (slot A h (j/A+1) (A-1-j%A))
        (Nat.min_le_left _ _) (Nat.min_le_left _ _),decide_eq_decide]
    exact slot_step sh hr (by omega)
  · intro k x hx
    let j := B-1-x
    have idx : j = A*(h-1)+(A-1-x) := by
      have e : A*(h-1)+A=B := by
        rw [←Nat.mul_succ,show (h-1).succ=h by omega,←hb]
      omega
    have div : j/A=h-1 := by
      rw [idx,Nat.mul_add_div hA,Nat.div_eq_of_lt (by omega : A-1-x<A),Nat.add_zero]
    have md : j%A=A-1-x := by
      rw [idx,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : A-1-x<A)]
    have le : (if mask k (x/6) then spin m x else x) ≤ A := by
      split
      · exact spin_bound sh (by omega)
      · omega
    rw [compareBit,show batch k+B-1-x+A=batch k+B+(A-1-x) by omega,
      show batch k+B-1-x=batch k+j by omega,read _ _ (by omega) (by omega),
      next _ _ hx,div,md,show A-1-(A-1-x)=x by omega,
      cancel k (slot A h (h-1) x) _ (Nat.min_le_left _ _) le,slot_bits sh _ _ _ hx]
  · intro j hj
    rw [compareBit,compareBit,Nat.add_assoc i j A,Nat.add_assoc (i+p) j A,
      he j (by omega),he _ hj]

end IGrid
