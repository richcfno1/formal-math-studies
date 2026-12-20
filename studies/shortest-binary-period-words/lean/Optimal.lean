import Morphism
namespace Borders

/-- Bit i is position i of 001001100100, starting at zero. -/
def seed : Word := Nat.testBit 612

def A : Nat → Word
  | 0 => seed
  | t+1 => gamma (A t)

def size : Nat → Nat
  | 0 => 12
  | t+1 => 4*size t-2

theorem size_min (t : Nat) : 12≤size t := by
  induction t with
  | zero => exact Nat.le_refl 12
  | succ t ih => rw [size]; omega

theorem size_eq (t : Nat) : 96*size t = 17*4^(t+3)+64 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := size_min t
    rw [size,show t+1+3=t+3+1 by omega,Nat.pow_succ]
    omega

variable {n p : Nat} {w : Word}

theorem extremal (g : Near w n) (h : 3≤p) (f : p≤count w n) :
    17*4^p+64 ≤ 96*n := by
  have s := lower g (h.trans f)
  have z := Nat.pow_le_pow_right (by decide : 4>0) f
  omega

theorem exact_count (g : Near w n) (h : 3≤p) (f : p≤count w n)
    (u : 17*4^p+64=96*n) : count w n=p := by
  by_contra t
  have z := Nat.pow_lt_pow_right (by decide : 1<4) (show p<count w n by omega)
  have := lower g (h.trans f)
  omega

theorem seed_digits :
    List.map seed (List.range 12) =
    [false,false,true,false,false,true,true,false,false,true,false,false] := by decide

theorem construction (t : Nat) :
    Free (A t) (size t) ∧ A t 0=A t (size t-1) ∧ count (A t) (size t)=t+3 := by
  induction t with
  | zero =>
    rw [A,size]
    refine ⟨free_of_check ?_,rfl,?_⟩
    · decide +kernel
    · rw [direct (by decide)]
      decide +kernel
  | succ t ih =>
    have := size_min t
    obtain ⟨f,h,c⟩ := ih
    have u := f.gamma_preserved
    have r := gamma_extra (by omega : 2≤size t) h
    have a := gamma_letters (A t) (by omega : 1≤size t)
    rw [A,size]
    refine ⟨u,?_,exact_count u.near (by omega) (by omega) (size_eq (t+1)).symm⟩
    rw [a.1,a.2,h]

theorem shortest (t : Nat) (g : Near w n) (c : t+3≤count w n) :
    size t ≤ n := by
  have z := extremal g (by omega) c
  rw [←size_eq] at z
  omega

end Borders
