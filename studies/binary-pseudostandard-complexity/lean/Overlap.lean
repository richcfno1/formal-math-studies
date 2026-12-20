import Slots
namespace SixN
variable {u : Stream} {m p j r : Nat} {e f t : Bool}

theorem xor_swap (a b c : Bool) : (a ^^ b ^^ c)=(a ^^ c ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem candidate (b : Mirror u m e) (c : Closes u m p t)
    (h : Mirror u j t) (hj : j<m) (v : (u j ^^ t)=(u m ^^ e)) :
    p≤2*m-j := by
  apply c.bound (by omega) (by omega)
  intro i k im km s
  by_cases x : i=m
  · subst i
    rw [b k j (by omega),xor_swap,v]
    simp
  by_cases y : k=m
  · subst k
    rw [b i j (by omega)]
    have r := congrArg (fun z => z ^^ t ^^ e) v
    simpa [xor_swap (u m) e t] using r
  rw [b i (m-1-i) (by omega),b k (m-1-k) (by omega),
    h (m-1-i) (m-1-k) (by omega),xor_swap]

theorem slot_upper (b : Mirror u m e) (c : Closes u m p t) :
    slot u m t (u m ^^ e)+p ≤ 2*m+2 := by
  have l := limit u m t (u m ^^ e)
  rcases spec u m t (u m ^^ e) with z|⟨z,h⟩|⟨i,z,h,v⟩
  · have := c.upper; omega
  · subst t
    have a : p≤2*m+1 := by
      apply c.bound (by omega) (by omega)
      intro i k im km eq
      rw [show i=k by omega,Bool.xor_false]
    omega
  · have := candidate b c h (by omega) v
    omega

theorem overlap (b : Mirror u m e) (c : Closes u m p t) :
    slot u m t (u m ^^ e)+p=2*m+2 := by
  have a := slot_upper b c
  have mp := c.1
  by_cases h : 2*m<p
  · by_cases q : 2*m+1=p
    · have v := c.2.1 m m (by omega)
      have w : t=false := by
        exact Bool.xor_right_inj.mp (v.symm.trans (Bool.xor_false _).symm)
      subst t
      have := at_least u m (u m ^^ e)
      omega
    omega
  let j := 2*m-p
  have hj : j<m := by dsimp [j];omega
  have v : (u j ^^ t)=(u m ^^ e) := by
    have y := c.2.1 (m-1-j) m (by dsimp [j]; omega)
    rw [b (m-1-j) j (by omega)] at y
    have r := congrArg (fun z => z ^^ e ^^ t) y
    simpa [xor_swap (u m) t e] using r
  have z : Mirror u j t := by
    intro i k eq
    have y := c.2.1 (m-1-i) (m-1-k) (by dsimp [j] at eq; omega)
    rw [b (m-1-i) i (by omega),b (m-1-k) k (by omega),xor_swap (u k)] at y
    exact Bool.xor_left_inj.mp y
  have := (show Fits u t (u m ^^ e) (j+2) from Or.inr (Or.inr ⟨j,rfl,z,v⟩)).le
    (m:=m) (by omega)
  dsimp [j] at this
  omega

end SixN
