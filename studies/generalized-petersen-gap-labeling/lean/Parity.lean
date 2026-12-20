import Petersen

namespace GP

variable {n k : ℤ}

theorem alternating (x y : Word) (p : Cyclic n x) (t : Cyclic n y)
    (b : ∀ i, x i < 2 ∧ y i < 2) (d : Proper k x y)
    (hn : 3 ≤ n) (hk : 1 ≤ k) : n%2=0 ∧ k%2=1 := by
  have small (i : ℤ) : outer x y i ≤ 1 ∧ inner k x y i ≤ 1 := by
    have a := b (i-1)
    have c := b i
    have e := b (i+1)
    have f := b (i-k)
    have g := b (i+k)
    unfold outer inner gap
    omega
  have alt (i : ℤ) (hi : 0 ≤ i) :
      outer x y i=if i%2=0 then outer x y 0 else 1-outer x y 0 := by
    lift i to ℕ using hi
    induction i with
    | zero => simp
    | succ j h =>
      have a := small j
      have c := small (j+1)
      have e := (d j).1
      have f := small 0
      rw [Nat.cast_succ]
      split at h <;> split <;> omega
  have eq : outer x y n=outer x y 0 := by
    unfold outer
    rw [show n-1=0-1+n by ring,show n+1=0+1+n by ring,p,p,show y n=y 0 from by simpa using t 0]
  have a := small 0
  have c := small k
  have e := (d 0).2
  rw [zero_add] at e
  have f := (d k).2.2
  have g := alt n (by omega)
  have h := alt k (by omega)
  split at g <;> split at h <;> omega

theorem binary (h : Realizes n k 2) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    n%2=0 ∧ k%2=1 := by
  obtain ⟨x,y,p,t,b,d⟩ := h
  exact alternating x y p t b d hn hk

theorem bipartite (a : n%2=0) (b : k%2=1) : Realizes n k 2 := by
  let x : Word := fun i => (i%2).toNat
  let y : Word := fun _ => 1
  have A (i : ℤ) : outer x y i = x i := by unfold outer gap; dsimp [x,y]; omega
  have B (i : ℤ) : inner k x y i = 1-x i := by unfold inner gap; dsimp [x,y]; omega
  refine ⟨x,y,fun i => by dsimp [x]; omega,fun _ => rfl,fun i => by dsimp [x,y]; omega,?_⟩
  intro i
  unfold Local
  rw [A,A,B,B]
  dsimp [x]
  omega

end GP
