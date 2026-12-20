import Weights
namespace Borders

def Tight (w : Word) (n : Nat) :=
  17*4^(count w n)*weight w (rhs w n)+offset w (rhs w n) = 96*n

def Optimal (w : Word) (n : Nat) :=
  17*4^(count w n)+64 = 96*n

variable {w v : Word} {n m a b : Nat}

theorem Cut.carry (e : Cut w n v m a b) (g : Near w n) (hn : 12≤n)
    (l : Long w n) (f : Bound v m) :
    Bound w n ∧ (Tight w n → Tight v m ∧
      Sharp (weight w (rhs w n)) (offset w (rhs w n))
        (weight v (rhs v m)) (offset v (rhs v m)) a b) := by
  have s := e.size
  have u := e.left
  have z := e.right
  have r := e.descend g
  have t := fits (firstFive r (by omega)) (suffix r (by omega)) u z
  have h₁ : ∀ i<2, w i=crop v a i := fun i q => e.read i (by omega)
  have h₂ : ∀ i<2, rhs w n i=lastCrop (rhs v m) b i := fun i q => e.right_read (by omega)
  rw [←weight_congr h₁ h₂,←offset_congr h₁ h₂] at t
  exact propagate t f (e.balance hn g l) s hn u z (offset_range ..).2

theorem invariant (w : Word) (n : Nat) (g : Near w n) (hn : 6≤n) : Bound w n := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases t : n<12
    · exact (small g t).2 hn
    by_cases l : Long w n
    · obtain ⟨v,m,a,b,e⟩ := decompose g (by omega) l
      have := e.size
      have := e.left
      have := e.right
      exact (e.carry g (by omega) l (ih m (by omega) v (e.descend g) (by omega))).1
    · exact (short_bound g (by omega) l).trans (by omega)

theorem lower (g : Near w n) (hc : 3≤count w n) : 17*4^(count w n)+64 ≤ 96*n := by
  have hn : 6≤n := by
    by_contra t
    have := (small g (by omega)).1 (by omega)
    omega
  have u := invariant w n g hn
  have i := Nat.mul_le_mul_left (17*4^(count w n)) (weight_lo w (rhs w n))
  rw [Nat.mul_one] at i
  exact (Nat.add_le_add i (offset_range ..).1).trans u

theorem tight_of_optimal (g : Near w n) (hn : 6≤n) (f : Optimal w n) :
    Tight w n ∧ weight w (rhs w n)=1 ∧ offset w (rhs w n)=64 := by
  have u := invariant w n g hn
  have i := weight_lo w (rhs w n)
  have j := (offset_range w (rhs w n)).1
  unfold Bound at u
  unfold Optimal at f
  have q : weight w (rhs w n)=1 := by
    by_contra t
    have k := Nat.mul_le_mul_left (17*4^(count w n)) (show 2≤weight w (rhs w n) by omega)
    have a : 0<4^(count w n) := Nat.pow_pos (by decide)
    omega
  refine ⟨?_,q,?_⟩ <;> rw [q,Nat.mul_one] at u
  · unfold Tight
    rw [q,Nat.mul_one]
    omega
  · omega

theorem Tight.longer (t : Tight w n) (g : Near w n) (hn : 12<n) : Long w n := by
  by_contra e
  have := short_bound g (by omega) e
  unfold Tight at t
  omega

end Borders
