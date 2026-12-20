import Split
import Mathlib.Tactic.Ring

namespace Borders

abbrev Sharp (y h z c a b : Nat) :=
  (y=1 → h=64 → a=1 ∧ b=1 ∧ z=2 ∧ c=128) ∧
  (y=2 → h=128 → (a+b)%2=0 → a=0 ∧ b=0 ∧ z=1 ∧ c=64)

abbrev Accept (y h z c a b g f : Nat) :=
  y*4^g ≤ z*4^f ∨
  (y*4^g=2*(z*4^f) ∧ h+96*(a+b) ≤ 2*c ∧ (h+96*(a+b)=2*c → Sharp y h z c a b))

def inspect (l r : Word) (a b : Nat) :=
  !(checkFree l 3 false && checkFree r 3 false) ||
   decide (Accept (weight (crop l a) (lastCrop r b)) (offset (crop l a) (lastCrop r b))
     (weight l r) (offset l r) a b (gained l r a b) (lost l r a b))

theorem all_steps :
    every (fun x => every (fun y => every (fun a => every (fun b =>
      inspect (Nat.testBit x) (Nat.testBit y) a b) 2) 2) 8) 8 := by
  decide +kernel

variable {w v l r : Word} {n m a b : Nat}

theorem fits (fl : Free l 5) (fr : Free r 5) (ha : a≤1) (hb : b≤1) :
    Accept (weight (crop l a) (lastCrop r b)) (offset (crop l a) (lastCrop r b))
      (weight l r) (offset l r) a b (gained l r a b) (lost l r a b) := by
  obtain ⟨x,i,u⟩ := pack l 3
  obtain ⟨y,j,z⟩ := pack r 3
  have g := every_iff.mp (every_iff.mp (every_iff.mp (every_iff.mp all_steps x i)
    y j) a (by omega)) b (by omega)
  have t : ∀ q : Word, Free q 5 → Free q 3 :=
    fun _ h i d f t => h i d f (by omega)
  rw [inspect,check_of_free (t _ fl) u,check_of_free (t _ fr) z] at g
  have t' : Accept (weight (crop (Nat.testBit x) a) (lastCrop (Nat.testBit y) b))
      (offset (crop (Nat.testBit x) a) (lastCrop (Nat.testBit y) b))
      (weight (Nat.testBit x) (Nat.testBit y)) (offset (Nat.testBit x) (Nat.testBit y))
      a b (gained (Nat.testBit x) (Nat.testBit y) a b) (lost (Nat.testBit x) (Nat.testBit y) a b) :=
    of_decide_eq_true g
  have e : ∀ i<4, crop (Nat.testBit x) a i=crop l a i := by
    intro p h
    rw [crop,crop,mu,mu,u _ (by omega)]
  have f : ∀ i<4, lastCrop (Nat.testBit y) b i=lastCrop r b i := by
    intro p h
    rw [lastCrop,lastCrop,crop,crop,mu,mu,z _ (by omega)]
  have a1 : ∀ i<2, crop (Nat.testBit x) a i=crop l a i := fun _ h => e _ (by omega)
  have b1 : ∀ i<2, lastCrop (Nat.testBit y) b i=lastCrop r b i := fun _ h => f _ (by omega)
  have a2 : ∀ i<2, Nat.testBit x i=l i := fun _ h => u _ (by omega)
  have b2 : ∀ i<2, Nat.testBit y i=r i := fun _ h => z _ (by omega)
  rw [weight_congr a1 b1,offset_congr a1 b1,weight_congr a2 b2,offset_congr a2 b2,
    gained,ends_congr _ e f,lost,same,u 0 (by decide),z 0 (by decide)] at t'
  exact t'

theorem weight_lo (l r : Word) : 1 ≤ weight l r := by
  unfold weight
  split_ifs <;> decide

theorem offset_range (l r : Word) : 64 ≤ offset l r ∧ offset l r ≤ 192 := by
  unfold offset
  split_ifs <;> decide

theorem propagate {y h z c p q g f : Nat}
    (ac : Accept y h z c a b g f) (cost : 17*4^p*z+c ≤ 96*m)
    (balance : q+f=p+g) (sz : n+a+b=2*m) (hn : 12≤n) (ha : a≤1) (hb : b≤1) (hh : h≤192) :
    (17*4^q*y+h ≤ 96*n) ∧
      (17*4^q*y+h = 96*n → 17*4^p*z+c = 96*m ∧ Sharp y h z c a b) := by
  have key : (17*4^q*y)*4^f = (17*4^p)*(y*4^g) := by
    calc
      _ = 17*4^(q+f)*y := by rw [Nat.pow_add];ring
      _ = _ := by rw [balance,Nat.pow_add];ring
  rcases ac with e|⟨e,t,u⟩
  · have s : 17*4^q*y ≤ 17*4^p*z := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<4^f by exact Nat.pow_pos (by decide))
      rw [key,Nat.mul_assoc (17*4^p)]
      exact Nat.mul_le_mul_left _ e
    omega
  · have s : 17*4^q*y = 2*(17*4^p*z) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0<4^f by exact Nat.pow_pos (by decide))
      rw [key,e]
      ring
    exact ⟨by omega,fun _ => ⟨by omega,u (by omega)⟩⟩

end Borders
