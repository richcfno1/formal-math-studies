import Local
namespace Borders
open Finset

variable {n m d i j k : Nat} {w v : Word}

def Long (w : Word) (n : Nat) := ∃ d ∈ periods w n, 6≤n-d

def basic (l r : Word) := 17 * 4^(ends l r (fun _ => true) 5) * weight l r + offset l r

def patch (l r : Word) :=
  !(checkFree l 5 false && checkFree r 5 false) || decide (basic l r ≤ 96*12)

set_option maxRecDepth 4000 in
theorem pairs :
    every (fun x => every (fun y => patch (Nat.testBit x) (Nat.testBit y)) 32) 32 := by
  decide +kernel

theorem check_of_free (h : Free w n) (u : ∀ i<n, v i=w i) : checkFree v n false := by
  apply every_iff.mpr
  intro j _
  dsimp
  apply every_iff.mpr
  intro i hi
  rw [Bool.not_eq_true']
  by_contra e
  have c := every_iff.mp (Bool.eq_true_of_not_eq_false e)
  apply h i (j+1) (by omega) (by omega)
  intro a ha
  rw [← u (i+a) (by omega),←u (i+(j+1)+a) (by omega)]
  exact beq_iff_eq.mp (c a (by omega))

theorem firstFive (h : Near w n) (hn : 5<n) : Free w 5 := by
  intro i d a b u
  have := h i d a (by omega) u
  omega

theorem suffix (h : Near w n) (hn : 5<n) : Free (rhs w n) 5 := by
  intro i d a b u
  apply (show n-1-(i+2*d) ≠ 0 by omega)
  apply (h (n-1-(i+2*d)) d a (by omega) ?_).1
  intro t ht
  have f := (u (d-t) (by omega)).symm
  simp only [rhs] at f
  rw [show n-1-(i+d+(d-t))=n-1-(i+2*d)+t by omega,
    show n-1-(i+(d-t))=n-1-(i+2*d)+d+t by omega] at f
  exact f

theorem basic_bound (h : Near w n) (hn : 5<n) : basic w (rhs w n) ≤ 96*12 := by
  obtain ⟨x,a,u⟩ := pack w 5
  obtain ⟨y,b,z⟩ := pack (rhs w n) 5
  have f := every_iff.mp (every_iff.mp pairs x a) y b
  rw [patch,check_of_free (firstFive h hn) u,check_of_free (suffix h hn) z] at f
  have q : decide (basic (Nat.testBit x) (Nat.testBit y) ≤ 96*12) := f
  have q' := of_decide_eq_true q
  have u' : ∀ i<2, Nat.testBit x i=w i := fun _ h => u _ (by omega)
  have z' : ∀ i<2, Nat.testBit y i=rhs w n i := fun _ h => z _ (by omega)
  rw [basic,weight_congr u' z',offset_congr u' z',ends_congr _ u z] at q'
  exact q'

theorem short_bound (h : Near w n) (hn : 5<n) (l : ¬ Long w n) :
    17*4^(count w n)*weight w (rhs w n)+offset w (rhs w n) ≤ 96*12 := by
  have e : count w n=ends w (rhs w n) (fun _ => true) 5 := by
    apply count_ends _ _ hn
    intro d
    constructor
    · intro f
      have u := mem_periods.mp f
      exact ⟨u.1,u.2.1,u.2.2,by by_contra t;exact l ⟨d,f,by omega⟩,rfl⟩
    · rintro ⟨a,b,t,_⟩
      exact mem_periods.mpr ⟨a,b,t⟩
  rw [e]
  exact basic_bound h hn

end Borders
