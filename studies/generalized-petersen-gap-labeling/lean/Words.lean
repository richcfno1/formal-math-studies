import Extend

namespace GP

def read (n : ℤ) (w : List ℕ) : Word := fun i => w.getD (i%n).toNat 0

theorem readCyclic (n : ℤ) (w : List ℕ) : Cyclic n (read n w) := by
  intro i
  simp [read]

def test (n k : ℤ) (q : ℕ) (x y : Word) : Bool :=
  (List.range n.toNat).all fun i =>
    decide (x i < q ∧ y i < q ∧ outer x y i ≠ outer x y (i+1) ∧
      inner k x y i ≠ inner k x y (i+k) ∧ outer x y i ≠ inner k x y i)

theorem testSound {n k : ℤ} {q : ℕ} {x y : Word} (hn : 0 < n) (p : Cyclic n x)
    (t : Cyclic n y) (h : test n k q x y=true) :
    (∀ i, x i < q ∧ y i < q) ∧ Proper k x y := by
  have C (i : ℤ) : x (i%n) < q ∧ y (i%n) < q ∧ Local k x y (i%n) := by
    have a := Int.emod_lt_of_pos i hn
    have b := Int.emod_nonneg i (show n≠0 by omega)
    have w := of_decide_eq_true (List.all_eq_true.mp h (i%n).toNat (List.mem_range.mpr (by omega)))
    rw [Int.toNat_of_nonneg b] at w
    exact w
  refine ⟨fun i => by rw [reduced p i,reduced t i]; exact ⟨(C i).1,(C i).2.1⟩,?_⟩
  exact fun i => (reducedLocal p t i).mpr (C i).2.2

theorem witness {n k : ℤ} {q : ℕ} (w v : List ℕ) (hn : 0 < n)
    (h : test n k q (read n w) (read n v)=true) : Realizes n k q := by
  exact ⟨_,_,readCyclic n w,readCyclic n v,testSound hn (readCyclic _ _) (readCyclic _ _) h⟩

def testsix (x : Word) : Bool :=
  (List.range 6).all fun j => decide (x (j+4)=x j)

theorem sixSound {x : Word} (h : testsix x=true) : border x := by
  intro j l r
  have w := of_decide_eq_true (List.all_eq_true.mp h j.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg l] at w

theorem seed {n : ℤ} (w v : List ℕ) (hn : 0 < n)
    (h : test n 2 3 (read n w) (read n v)=true)
    (a : testsix (read n w)=true) (b : testsix (read n v)=true) : Block n := by
  have c := testSound hn (readCyclic _ _) (readCyclic _ _) h
  exact ⟨_,_,readCyclic n w,readCyclic n v,c.1,c.2,sixSound a,sixSound b⟩

theorem tiny : Realizes 3 1 4 := witness [0,0,1] [1,3,0] (by decide) (by decide +kernel)
theorem other : Realizes 6 2 4 := witness [0,0,0,0,1,3] [3,0,1,2,0,0] (by decide) (by decide +kernel)

end GP
