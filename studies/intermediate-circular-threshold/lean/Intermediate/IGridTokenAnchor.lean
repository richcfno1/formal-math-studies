import Intermediate.IGridTokenAnchorBase

namespace IGrid

variable {m A h B i p t : Nat} {batch : Nat → Nat} {mask : Nat → Nat → Bool}
  {u : Nat → Bool}

namespace Trace
variable (s : Trace m A h B batch mask u)
include s

theorem locate (v : Nat) : ∃ k, batch k ≤ v ∧ v < batch (k+1) := by
  have := s.room
  have := s.ha
  induction v with
  | zero =>
    have := s.step 0
    exact ⟨0,by rw [s.zero];omega,by omega⟩
  | succ v ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases e : v+1 = batch (k+1)
    · have := s.step (k+1)
      exact ⟨k+1,by omega,by omega⟩
    · exact ⟨k,by omega,by omega⟩

/-- Any mark sufficiently far from the start lies within 2A positions
after an anchor. This includes all possible bits near a modified join. -/
theorem nearby (v : Nat) (hv : 2*A ≤ v) (hit : Mark u v) :
    ∃ l, anchor batch B (reach m A) l ≤ v ∧ v ≤ anchor batch B (reach m A) l+2*A := by
  have := s.room
  have := s.ha
  have := s.lo
  have bound : reach m A ≤ A+1 := by unfold reach;split <;> omega
  obtain ⟨k,lo,hi⟩ := s.locate v
  by_cases early : v < batch k+6
  · cases k with
    | zero => rw [s.zero] at early;omega
    | succ k =>
      have := s.step k
      exact ⟨k,by unfold anchor;omega,by unfold anchor;omega⟩
  · have := s.step k
    refine ⟨k,?_,by unfold anchor;omega⟩
    exact Nat.le_of_not_lt (fun h => s.no_early k v (by omega) h hit)

theorem match_mark (eq : ∀ r, r+A<t → u (i+r)=u (i+p+r))
    (v : Nat) (lo : i ≤ v) (hi : v+3*A < i+t) :
    Mark u v ↔ Mark u (v+p) := by
  have := s.ha
  have h (j : Nat) (hj : j ≤ 4) : u (v+j) = u (v+p+j) := by
    have he := eq (v+j-i) (by omega)
    rwa [show i+(v+j-i)=v+j by omega,show i+p+(v+j-i)=v+p+j by omega] at he
  unfold Mark
  rw [h 1 (by decide),h 3 (by decide),h 4 (by decide)]
  have he := h 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero] at he
  rw [he]

theorem recover (eq : ∀ r, r+A<t → u (i+r)=u (i+p+r)) (k l : Nat)
    (lo : i+2*A ≤ anchor batch B (reach m A) k)
    (hi : anchor batch B (reach m A) k+3*A < i+t)
    (he : anchor batch B (reach m A) k+p = anchor batch B (reach m A) l) :
    mask k = mask l := by
  have := s.lo
  have := s.room
  have bound : 6*m+1 ≤ reach m A ∧ reach m A ≤ A+1 := by unfold reach;split <;> omega
  unfold anchor at lo hi he
  funext j
  by_cases out : m ≤ j
  · exact s.outside _ _ _ out
  let x := 6*j+5
  have read_bit (a : Nat) : u (batch a+B-1-x) = mask a j := by
    rw [s.last a x (by omega),bits,show x/6=j by omega]
    have hx : x%2 = 1 := by omega
    simp [hx,show x < 6*m by omega,show 3 ≤ x%6 by omega]
  have e := eq (batch k+B-1-x-i) (by omega)
  rw [show i+(batch k+B-1-x-i) = batch k+B-1-x by omega,
      show i+p+(batch k+B-1-x-i) = batch l+B-1-x by omega,read_bit,read_bit] at e
  exact e

theorem align (eq : ∀ r, r+A<t → u (i+r)=u (i+p+r)) (k : Nat)
    (lo : i+2*A ≤ anchor batch B (reach m A) k)
    (hi : anchor batch B (reach m A) k+3*A < i+t) :
    ∃ l, anchor batch B (reach m A) k+p = anchor batch B (reach m A) l ∧
      mask k = mask l := by
  let v := anchor batch B (reach m A) k
  have ht := (s.match_mark eq v (by omega) hi).mp (s.marked k)
  obtain ⟨l,le,near⟩ := s.nearby (v+p) (by omega) ht
  let y := anchor batch B (reach m A) l
  have h : v+p = y := by
    by_cases same : v+p = y
    · exact same
    have hpre : Mark u (y-p) := by
      apply (s.match_mark eq (y-p) (by omega) (by omega)).mpr
      rw [Nat.sub_add_cancel (by omega : p ≤ y)]
      exact s.marked l
    have := s.ha
    have := s.room
    have := s.lo
    have bound : reach m A ≤ A+1 := by unfold reach;split <;> omega
    have hh : v = batch k+B-reach m A := rfl
    exact False.elim (s.no_early k (y-p) (by omega) (by omega) hpre)
  exact ⟨l,h,s.recover eq k l lo hi h⟩

end Trace

theorem anchorAlign
    (ha : 26 ≤ A) (hh : 14 ≤ h) (hb : B=A*h) (lo : 6*m+2≤A) (hi : A≤6*m+7)
    (zero : batch 0=0)
    (step : ∀ k, batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1)
    (top : ∀ k, mask k (m-1)=true)
    (outside : ∀ k l j, m≤j → mask k j = mask l j)
    (reg : ∀ k j, 6 ≤ j → j+A < B → u (batch k+j) = decide ((A-1-j%A)%2=0))
    (last : ∀ k x, x<A → u (batch k+B-1-x) = bits m mask k x)
    (eq : ∀ r, r+A<t → u (i+r)=u (i+p+r)) :
    ∀ k, i+2*A ≤ anchor batch B (reach m A) k → anchor batch B (reach m A) k+3*A < i+t →
      ∃ l, anchor batch B (reach m A) k+p=anchor batch B (reach m A) l ∧ mask k=mask l :=
  Trace.align ⟨ha,hh,hb,lo,hi,zero,step,top,outside,reg,last⟩ eq

end IGrid
