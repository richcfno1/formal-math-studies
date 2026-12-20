import Result

namespace Backward

/-- 0,1,2 count initial zeros. 3 accepts every remaining suffix.
    4 reads the first run of ones. 5,6,7 count later consecutive ones.
    8 is a rejecting sink. -/
def monitor (q : Nat) (b : Bool) : Nat :=
  if q == 3 || q == 8 then q
  else if q < 3 then (if b then 4 else q+1)
  else if b then (if q == 4 then 4 else q+1)
  else 5

def track (q : Nat) := (monitorRows >>> (4*q)) &&& 15

def classOf (q : Nat) : List Bool → Nat
  | [] => q
  | x :: xs => classOf (monitor q x) xs

theorem monitor_origin : track 0 = 0 := by decide +kernel

theorem monitor_check :
    every (fun q =>
      (track (edge q false) == monitor (track q) false) &&
      (track (edge q true) == monitor (track q) true) &&
      (decide (label q < 3) == decide (track q ≠ 8))) 722 = true := by decide +kernel

theorem congruent (q : Nat) (w : List Bool) (hq : q<722) :
    label (scan q w) < 3 ↔ classOf (track q) w ≠ 8 := by
  induction w generalizing q with
  | nil =>
    have e := every_true monitor_check hq
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    simpa only [decide_eq_decide,scan,classOf] using e.2
  | cons b w ih =>
    have e := every_true monitor_check hq
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    have v : edge q b < 722 := size_bound [b] q hq
    rw [scan,classOf,ih _ v]
    cases b
    · rw [e.1.1]
    · rw [e.1.2]

theorem exact_domain (w : List Bool) : output w < 3 ↔ classOf 0 w ≠ 8 := by
  unfold output
  rw [congruent 0 w (by decide),monitor_origin]

theorem arbitrary_board {m i : Nat} {U : Finset Nat} {w : List Bool} (hm : 3 < m)
    (h : View (m+1) i U w) (hd : classOf 0 w ≠ 8) :
    grundy (m+1) 3 m i U = output w :=
  correct hm h ((exact_domain w).mpr hd)

end Backward
