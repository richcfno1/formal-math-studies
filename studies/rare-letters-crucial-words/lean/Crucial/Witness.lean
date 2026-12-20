import Crucial.Words

namespace Crucial

variable {n : Nat}

/-- A finite implementation of the interval definition. -/
def runB (v : Word n) (k i p : Nat) : Bool :=
  0 < p && i+k*p ≤ v.length && (List.range k).all fun t =>
    (List.finRange n).all fun x => freq v (i+t*p) p x == freq v i p x

theorem runB_iff {v : Word n} {k i p : Nat} : runB v k i p = true ↔ Run v k i p := by
  simp [runB, Run, List.all_eq_true, and_assoc]

def freeB (w : Word n) (k : Nat) : Bool :=
  (List.range (w.length/k+1)).all fun p =>
    (List.range (w.length-k*p+1)).all fun i => !runB w.reverse k i p

theorem freeB_ok {w : Word n} {k : Nat} (hk : 0 < k) (h : freeB w k = true) :
    Free w k := by
  intro i p g
  have len := g.2.1
  rw [List.length_reverse] at len
  have le : p ≤ w.length/k := (Nat.le_div_iff_mul_le hk).mpr (by
    rw [Nat.mul_comm]; omega)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p
    (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega))
  simp [runB_iff.mpr g] at hh

def uniqueB (w : Word n) (k : Nat) (p : Fin n → Nat) : Bool :=
  (List.finRange n).all fun x =>
    runB (x :: w.reverse) k 0 (p x) &&
    (List.range ((w.length+1)/k+1)).all fun q =>
      !runB (x :: w.reverse) k 0 q || q == p x

theorem uniqueB_ok {w : Word n} {k : Nat} {p : Fin n → Nat}
    (hk : 0 < k) (h : uniqueB w k p = true) (x : Fin n) (q : Nat) :
    Completion w k x q ↔ q = p x := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x (List.mem_finRange _))
  constructor
  · intro g
    have len := g.2.1
    simp at len
    have le : q ≤ (w.length+1)/k := (Nat.le_div_iff_mul_le hk).mpr (by
      rw [Nat.mul_comm]; exact len)
    have t := List.all_eq_true.mp hh.2 q (List.mem_range.mpr (by omega))
    simpa [runB_iff.mpr g] using t
  · rintro rfl
    exact runB_iff.mp hh.1

def witness : Word 4 :=
  [3,3,2,3,3,3,3,3,3,1,0,1,0,2,2,0,2,3,1,2,1,3,2,3,
   3,0,1,3,3,2,3,3,3,3,3,1,2,0,3,3,1,2,1,0,2,3,1,2,
   0,2,3,0,3,1,3,2,3,3,3,3,0,2,3,2,1,3,1,0,0,2,3,2,
   2,1,1,0,1,3,3,3,3,3,3,2,3,0,2,3,3,0,2,3,3,2,3,0,
   2,1,2,3,3,0,1,1,3,3,1,1,3,3,2,0,3,1,2,2,3,0,3,1,
   3,3,2,1,0,2,3,3,3,0,1,3,2,3,1,2,3,3,1,3,2,0,2,0,
   3,1,3,2,1,3,3,3,3,2,2,1,3,0,3,1,0,3,2,3,3,3,2,0,
   1,1,0,3,3,2,1,3,3,2,0,2,0,1,3,3,2,3,1,3]

def width : Fin 4 → Nat
  | 0 => 5
  | 1 => 14
  | 2 => 26
  | 3 => 27

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem witness_length : witness.length = 188 := by decide +kernel
theorem witness_count : witness.count 0 = 28 ∧ witness.count 1 = 35 ∧
    witness.count 2 = 42 ∧ witness.count 3 = 83 := by decide +kernel

theorem witness_free : Free witness 7 := freeB_ok (by decide) (by decide +kernel)

theorem witness_unique (x : Fin 4) (q : Nat) :
    Completion witness 7 x q ↔ q = width x :=
  uniqueB_ok (by decide) (by decide +kernel) x q

theorem witness_least (x : Fin 4) : Least witness 7 x (width x) :=
  ⟨(witness_unique x _).mpr rfl, fun q g => Nat.le_of_eq ((witness_unique x q).mp g).symm⟩

theorem witness_strong : Strong witness 7 := by
  refine ⟨?_,witness_free⟩
  intro x
  refine ⟨?_,width x,(witness_least x).1⟩
  have hm : ∀ i : Fin 4, i ∈ witness := by decide +kernel
  exact hm x

theorem witness_failure : Failure witness 7 := by
  refine ⟨id,width,?_,witness_least,?_⟩
  · refine ⟨fun _ _ e => e, ?_, fun i => (witness_least i).1, ?_⟩
    · decide +kernel
    · unfold Rare
      decide +kernel
  · intro x
    refine ⟨_,witness_least x,?_⟩
    have hm : ∀ i, width i ≤ width 3 := by decide +kernel
    exact hm x

end Crucial
