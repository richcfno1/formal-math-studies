import Circular.GridLoc

/-! A comparison at a nonzero column offset in the first six rows. -/
namespace Grid
variable {m A h K : Nat}

def Kind (m d v x y : Nat) : Prop :=
  (x%2=0 ∧ y%2=0) ∨
  (x%6=5 ∧ y%6=3 ∧ x<6*m ∧ y<6*m ∧ v=2 ∧ x=y+2) ∨
  (x%6=3 ∧ y%2=0 ∧ x<6*m ∧ v<2*d) ∨
  (x%2=0 ∧ y%6=5 ∧ y<6*m ∧ v<2*d)

set_option maxHeartbeats 3000000 in
private theorem unroll (g : Clock m A K) (sh : Shape m A h)
    {x y R D d v : Nat} (hx : x < A) (hy : y < A)
    (hv : 0 < v) (va : v < A) (hd : d ≤ 5)
    (move : (D=d ∧ y+v=x) ∨ (D=d+1 ∧ y+v=x+A))
    (eq : color g h (R/h) (R%h) x = color g h ((R+D)/h) ((R+D)%h) y) :
    0 < d ∧ Kind m d v x y := by
  have := sh.low
  have := sh.min
  have := sh.left
  have := sh.right
  have hh : 0<h := by omega
  have hr := Nat.mod_lt R hh
  have hs := Nat.mod_lt (R+D) hh
  have ⟨_,px,sx⟩ := slot_range sh hr hx
  have ⟨_,py,sy⟩ := slot_range sh hs hy
  have oddx := fun (ho : x%2=1) => slot_odd ho h (R%h)
  have oddy := fun (ho : y%2=1) => slot_odd ho h ((R+D)%h)
  have fixed (hrd : (R+D)%h=R%h+D ∨ (R+D)%h+h=R%h+D)
      (e : slot h (R%h) x = slot h ((R+D)%h) y) :
      0 < d ∧ Kind m d v x y := by
    by_cases ox : x%2=1
    · have := oddx ox; have := oddy (by omega); omega
    · exact ⟨by omega,.inl ⟨by omega,by omega⟩⟩
  unfold color at eq
  rcases two_rows (R:=R) (D:=D) (by omega : D<h) with ⟨b,s⟩ | ⟨b,s⟩
  · rw [b] at eq
    exact fixed (.inl s) (mark_inj g eq)
  rw [b] at eq
  rcases transition g eq with ⟨same,_⟩ | ⟨jump,act⟩
  · exact fixed (.inr s) same
  have hyz := act.1
  unfold zone at hyz
  have hxz := (mark_info g _ _).2.mp (eq.symm ▸ (mark_info g _ _).2.mpr act.1)
  unfold zone at hxz
  rcases jump with ⟨rem,e⟩ | ⟨rem,e⟩ | ⟨rem,e⟩ | ⟨rem,e⟩
  · have := oddx (by omega)
    exact ⟨by omega,.inr (.inr (.inl ⟨by omega,by omega,by omega,by omega⟩))⟩
  · have := oddx (by omega); have := oddy (by omega)
    exact ⟨by omega,.inr (.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩)⟩
  · exact ⟨by omega,.inl ⟨by omega,by omega⟩⟩
  · have := oddy (by omega)
    exact ⟨by omega,.inr (.inr (.inr ⟨by omega,by omega,by omega,by omega⟩))⟩

theorem near (g : Clock m A K) (sh : Shape m A h)
    {i d v : Nat} (hv : 0 < v) (va : v < A) (hd : d ≤ 5)
    (eq : word g h i = word g h (i+(A*d+v))) :
    0<d ∧ Kind m d v (col A i) (col A (i+(A*d+v))) := by
  have ha : 0<A := by omega
  rw [← Nat.add_assoc] at eq ⊢
  change color g h (i/A/h) (i/A%h) (col A i) =
    color g h ((i+A*d+v)/A/h) ((i+A*d+v)/A%h) (col A (i+A*d+v)) at eq
  rcases offset i d v va with ⟨b,s⟩ | ⟨b,s⟩
  · rw [b] at eq
    exact unroll g sh (col_lt i ha) (col_lt _ ha) hv va hd (.inl ⟨rfl,s⟩) eq
  · rw [b,Nat.add_assoc (i/A) d 1] at eq
    exact unroll g sh (col_lt i ha) (col_lt _ ha) hv va hd (.inr ⟨rfl,s⟩) eq

end Grid
