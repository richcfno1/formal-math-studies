import Orbit

namespace Backward
open Finset
noncomputable section
open scoped Classical

variable {m i : ℕ} {U : Finset ℕ}

def initial (m : ℕ) := (range (m+1)).erase 0

theorem beginView (m : ℕ) : View (m+1) 0 (initial m) (ones m) :=
  view_start (Nat.succ_pos m)

/-- The machine reads every reachable position correctly, including all
    positions that require suboptimal moves to reach. -/
theorem all_positions (hm : 3 < m) (hr : Reachable m i U) :
    ∃ w, View (m+1) i U w ∧ output w < 3 ∧
      grundy (m+1) 3 m i U = output w ∧ scan 0 w < 722 := by
  have a : ∃ w, View (m+1) i U w ∧ output w < 3 := by
    induction hr with
    | initial => exact ⟨_,beginView m,admissible m hm⟩
    | move _ l ih =>
      obtain ⟨w,h,b⟩ := ih
      exact advance hm h b l
  obtain ⟨w,h,b⟩ := a
  exact ⟨w,h,b,correct hm h b,size_bound w 0 (by decide)⟩

theorem forward_open (hm : 3 < m) :
    Shift 3 (ones m) (ones (m-3) ++ [false,true,true]) := by
  refine ⟨[true,true],ones (m-3),rfl,?_,rfl⟩
  have h : ones m = ones 3 ++ ones (m-3) := by
    unfold ones
    rw [← List.replicate_add,show 3+(m-3)=m by omega]
  exact h

theorem back_open (hm : 3 < m) :
    Shift m (ones m) (false :: ones (m-1)) := by
  refine ⟨ones (m-1),[],?_,?_,rfl⟩
  · simp [ones]; omega
  · have h : ones m = ones (m-1) ++ ones 1 := by
      unfold ones
      rw [← List.replicate_add,show m-1+1=m by omega]
    exact h

theorem opened {d : ℕ} {v : List Bool} (hm : 3 < m)
    (s : Shift d (ones m) v) (hv : output v < 3) :
    d ∈ initial m ∧ value (m+1) 3 m (initial m) d = output v := by
  have u := (beginView m).move s
  have w := (beginView m).after s
  obtain ⟨L,R,rfl,e,_⟩ := s
  have h := congrArg List.length e
  simp only [ones,List.length_replicate,List.length_append,List.length_cons] at h
  have r : (0+(L.length+1))%(m+1) = L.length+1 := by
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  rw [r] at u w
  exact ⟨u,by rw [value,ite_eq_left u]; exact correct hm w hv⟩

theorem openings (hm : 3 < m) :
    3 ∈ initial m ∧ m ∈ initial m ∧
    (grundy (m+1) 3 m 0 (initial m),value (m+1) 3 m (initial m) 3,
      value (m+1) 3 m (initial m) m) = formula m := by
  have h := identity m hm
  have bound : (formula m).2.1 < 3 ∧ (formula m).2.2 < 3 := by
    unfold formula
    split
    · decide
    split
    · decide
    split <;> decide
  rw [← h] at bound
  have f := opened hm (forward_open hm) bound.1
  have b := opened hm (back_open hm) bound.2
  refine ⟨f.1,b.1,?_⟩
  rw [f.2,b.2,correct hm (beginView m) (admissible m hm)]
  exact h

/-- Tan and Ward, INTEGERS 14 (2014), G06, Conjecture 4.18. -/
theorem conjecture418 (m : ℕ) (hm : 3 < m) : Gamma 3 m (m+1) ↔ m%4=2 := by
  change Lost (m+1) 3 m 0 (initial m) ↔ _
  rw [zero_iff]
  have e : grundy (m+1) 3 m 0 (initial m) = (formula m).1 :=
    congrArg Prod.fst (openings hm).2.2
  rw [e]
  unfold formula
  split
  · simp;omega
  split
  · simp;omega
  split <;> simp <;> omega

end
end Backward
