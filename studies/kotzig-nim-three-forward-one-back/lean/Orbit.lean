import Transfer

namespace Backward

def ones (k : Nat) := List.replicate k true

def rating (m : Nat) :=
  (output (ones m),output (ones (m-3) ++ [false,true,true]),
   output (false :: ones (m-1)))

def formula (m : Nat) : Nat × Nat × Nat :=
  if m%2=1 then (1,0,0)
  else if m%4=0 then (2,1,0)
  else if m=6 then (0,2,2)
  else (0,1,1)

theorem closed_edges : every
    (fun q => decide (edge q false < 722) && decide (edge q true < 722)) 722 = true := by
  decide +kernel

theorem size_bound (v : List Bool) (q : Nat) (hq : q < 722) : scan q v < 722 := by
  induction v generalizing q with
  | nil => exact hq
  | cons z v ih =>
    have t := every_true closed_edges hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    cases z
    · exact ih _ t.1
    · exact ih _ t.2

theorem small_table :
    every (fun k => rating (k+4) == formula (k+4)) 37 = true := by decide +kernel

theorem loop0 : scan 0 (ones 38) = scan 0 (ones 14) := by decide +kernel

theorem loop1 :
    scan (edge 0 false) (ones 40) = scan (edge 0 false) (ones 16) := by decide +kernel

theorem loop (q d k : Nat) (h : scan q (ones (d+24)) = scan q (ones d))
    (le : d ≤ k) : scan q (ones (k+24)) = scan q (ones k) := by
  have e : ones (k+24) = ones (d+24) ++ ones (k-d) := by
    unfold ones
    rw [← List.replicate_add, show d+24+(k-d)=k+24 by omega]
  have f : ones k = ones d ++ ones (k-d) := by
    unfold ones
    rw [← List.replicate_add, show d+(k-d)=k by omega]
  rw [e,f,read_append,read_append,h]

theorem periodic (m : Nat) (hm : 17 ≤ m) : rating (m+24) = rating m := by
  unfold rating output
  rw [show m+24-3=m-3+24 by omega, show m+24-1=m-1+24 by omega,
    read_append,read_append,scan.eq_2 _ false (ones (m-1+24)),scan.eq_2 _ false (ones (m-1)),loop 0 14 _ loop0 (by omega),
    loop 0 14 _ loop0 (by omega),loop (edge 0 false) 16 _ loop1 (by omega)]

theorem identity (m : Nat) (hm : 4 ≤ m) : rating m = formula m := by
  by_cases h : m<41
  · have t := every_true (r:=m-4) small_table (by omega)
    simpa only [beq_iff_eq, Nat.sub_add_cancel hm] using t
  · have t := periodic (m-24) (by omega)
    rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at t
    rw [t,identity (m-24) (by omega)]
    unfold formula
    rw [show (m-24)%2=m%2 by omega, show (m-24)%4=m%4 by omega,
      ite_eq_right (by omega : m-24 ≠ 6), ite_eq_right (by omega : m ≠ 6)]
termination_by m

theorem admissible (m : Nat) (hm : 4 ≤ m) : output (ones m) < 3 := by
  have h : output (ones m) = (formula m).1 := congrArg Prod.fst (identity m hm)
  rw [h]
  unfold formula
  split
  · decide
  split
  · decide
  split <;> decide

end Backward
