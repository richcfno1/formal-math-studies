import Circular.GridLoc
/-! A matched pair of off-centre odd columns can have at most one matched
neighbour. If the displacement is one row plus two positions it has none. -/
namespace Grid
variable {m A h K : Nat}

private theorem neighbor (g : Clock m A K) (sh : Shape m A h)
    {k r s y z d : Nat} (hy : y%6=3) (hyz : y<6*m) (hz : z+1=y ∨ z=y+1)
    (hr : r<h) (hs : s<h) (hd : d≤5) (hop : r+d=h+s)
    (on : live g k y)
    (e : color g h k r (z+2) = color g h (k+1) s z) :
    2 ≤ d ∧ slot h s z % 6 = 4 := by
  have := sh.left
  have := sh.low
  have := sh.min
  have hrz : z+2<A := by omega
  have hsz : z<A := by omega
  have ⟨_,px,sx⟩ := slot_range sh hr hrz
  have ⟨_,py,sy⟩ := slot_range sh hs hsz
  unfold color at e
  rcases transition g e with ⟨same, off⟩ | ⟨jump, _⟩
  · have zero : s=0 := by omega
    have addr : slot h s z = z := by
      rw [slot_even (by omega : z%2=0),zero]; simp [Nat.mod_eq_of_lt (show z<2*h by omega)]
    rw [addr] at off
    apply False.elim
    apply off
    refine ⟨by unfold zone; omega,?_⟩
    rw [show z/6=y/6 by omega]
    exact on.2
  · unfold jumps at jump
    omega

private theorem different {s z : Nat} (sh : Shape m A h) (hs : s<h)
    (hz : z%6=4) (lz : z<6*m) (f : slot h s z %6 = 4)
    (g : slot h s (z-2) %6 = 4) : False := by
  have := sh.low
  obtain ⟨_,_,x⟩ := slot_range sh hs (by omega : z<A)
  obtain ⟨_,_,y⟩ := slot_range sh hs (by omega : z-2<A)
  have hx := Nat.mod_lt (z+2*s) (show 0<2*h by omega)
  rw [← slot_even (by omega : z%2=0)] at hx
  have hy := Nat.mod_lt (z-2+2*s) (show 0<2*h by omega)
  rw [← slot_even (by omega : (z-2)%2=0)] at hy
  omega

theorem no_odd_pair (g : Clock m A K) (sh : Shape m A h)
    (i d : Nat) (hd : d ≤ 5)
    (E : Matches g h i (A*d+2) (d+1))
    {j : Nat} (jj : j ≤ 1) (dj : 1 ≤ d) (lj : d≥2 → j=1)
    (x : col A (i+j) %6 = 5) (y : col A (i+j+(A*d+2)) %6 = 3)
    (yl : col A (i+j+(A*d+2))<6*m)
    (xy : col A (i+j) = col A (i+j+(A*d+2))+2) : False := by
  have := sh.left
  have := sh.low
  have := sh.min
  have ha : 0<A := by omega
  have hh : 0<h := by omega
  have jjx : j ≤ col A i := by
    rcases (show j=0 ∨ j=1 by omega) with tj | tj
    · omega
    · rw [tj] at x y yl xy
      by_cases z : col A i = 0
      · have := row_step i ha
        omega
      omega
  have xi := (same_row ha jjx).2
  have off := offset i d 2 (by omega : 2<A)
  rw [Nat.add_assoc i (A*d) 2] at off
  have ⟨b, yi⟩ := off.resolve_right (by have := col_lt (i+(A*d+2)) ha; omega)
  let Y := col A (i+(A*d+2))
  have ll : j ≤ Y := by unfold Y; omega
  have yj := (same_row ha ll).2
  rw [Nat.add_right_comm i j (A*d+2)] at y yl xy
  have ay : (Y-j)%6=3 ∧ Y-j<6*m := by unfold Y; omega
  let R := i/A
  have eqs (l : Nat) (hl : l≤d) (hy : l≤Y) :
      color g h (R/h) (R%h) (Y-l+2) =
      color g h ((R+d)/h) ((R+d)%h) (Y-l) := by
    have e := E l (by omega)
    rw [get_color g ha (by unfold Y at hy; omega : l ≤ col A i),
      get_color g ha (show l≤col A (i+(A*d+2)) from hy),b,
      show col A i-l=Y-l+2 by unfold Y at *; omega] at e
    exact e
  have center := eqs j (by omega) ll
  unfold color at center
  rw [slot_odd (by omega : (Y-j+2)%2 = 1),slot_odd (by omega : (Y-j)%2 = 1)] at center
  have ⟨batch,hop⟩ := (two_rows (R:=R) (D:=d) (by omega : d<h)).resolve_left (by
    rintro ⟨b',_⟩
    rw [b'] at center
    have := mark_inj g center
    omega)
  rw [batch] at center
  have on := ((transition g center).resolve_left (by omega)).2
  have adj (l : Nat) (hl : l≤d) (hy : l≤Y) (ne : Y-l+1=Y-j ∨ Y-l=Y-j+1) :
      2≤d ∧ slot h ((R+d)%h) (Y-l) %6=4 := by
    have e := eqs l hl hy
    rw [batch] at e
    exact neighbor g sh ay.1 ay.2 ne (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) hd
      (by omega) on e
  have heavy : 2≤d := by
    rcases (show j=0 ∨ j=1 by omega) with tj | tj
    · exact (adj 1 dj (by omega) (by omega)).1
    · exact (adj 0 (by omega) (by omega) (by omega)).1
  have hj := lj heavy
  exact different sh (Nat.mod_lt _ hh) (show Y%6=4 by omega) (by omega)
    (adj 0 (by omega) (by omega) (by omega)).2
    (adj 2 heavy (by omega) (by omega)).2

end Grid
