import Limit.GridLoc

/-!
Row-aligned matches. In six successive columns of a row, at least one
even column points outside the moving zones. For a shorter match,
a jump between two even addresses forces the neighbouring odd letter
to change.
-/
namespace Grid
variable {m A h K : Nat}

private theorem slots_inj (sh : Shape m A h) {r s x : Nat} (hr : r < h) (hs : s < h)
    (hx : x < A) (he : x%2 = 0) (eq : slot h r x = slot h s x) : r = s := by
  have a := (slot_range sh hr hx).2.2
  have b := (slot_range sh hs hx).2.2
  omega

private theorem aligned_at (g : Clock m A K) (sh : Shape m A h) {R d x : Nat}
    (hx : x < A) (he : x%2 = 0) (hz : ¬zone m (slot h (R%h) x))
    (eq : color g h (R/h) (R%h) x = color g h ((R+d)/h) ((R+d)%h) x) :
    h ∣ d := by
  have hp : 0 < h := by have := sh.left; omega
  have e := slots_inj sh (Nat.mod_lt R hp) (Nat.mod_lt (R+d) hp) hx he
    (mark_fixed g eq hz)
  obtain ⟨a,b,hab⟩ := Nat.mod_eq_mod_iff.mp e
  rw [show d = a*h-b*h by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

/-- Shifting an even column by two either advances its slot by two or
wraps to zero. -/
private theorem two_step (sh : Shape m A h) {r x : Nat} (hr : r < h)
    (hx : x+2 < A) (he : x%2=0) :
    slot h r (x+2) = slot h r x+2 ∨ slot h r (x+2) = 0 := by
  have := sh.left
  have a := slot_range sh hr (show x < A by omega)
  have b := slot_range sh hr hx
  omega

private theorem fixed_even (sh : Shape m A h) {r c : Nat}
    (hr : r < h) (hc : c < A) (hl : 5 ≤ c) :
    ∃ x, x ≤ c ∧ c ≤ x+5 ∧ x%2=0 ∧ ¬zone m (slot h r x) := by
  let x := 2*((c-4)/2)
  have e : x%2=0 := by unfold x; omega
  have hi : x+4 ≤ c := by unfold x; omega
  have lo : c ≤ x+5 := by unfold x; omega
  have ev := (slot_range sh hr (show x < A by omega)).2.1
  have a := two_step sh hr (show x+2 < A by omega) e
  have b := two_step sh hr (show x+2+2 < A by omega) (by omega)
  by_cases z : zone m (slot h r x)
  · by_cases y : zone m (slot h r (x+2))
    · refine ⟨x+2+2,by omega,by omega,by omega,?_⟩
      unfold zone at *
      omega
    · exact ⟨x+2,by omega,by omega,by omega,y⟩
  · exact ⟨x,by omega,lo,e,z⟩

private theorem row_equal (g : Clock m A K) {i d l j : Nat}
    (ha : 0 < A) (e : Matches g h i (A*d) l) (hj : j < l) (le : j ≤ col A i) :
    color g h (i/A/h) (i/A%h) (col A i-j) =
      color g h ((i/A+d)/h) ((i/A+d)%h) (col A i-j) := by
  have w := e j hj
  rw [get_color g ha le,
    get_color g (i := i+A*d) (j := j) ha (by rw [shift_col]; exact le),
    Nat.add_mul_div_left _ _ ha,shift_col] at w
  exact w

private theorem aligned_long (g : Clock m A K) (sh : Shape m A h) (i d : Nat)
    (hd : 11 ≤ d) (e : Matches g h i (A*d) (max 2 d)) : h ∣ d := by
  have ha : 26 ≤ A := by have := sh.min; have := sh.low; omega
  have hp : 0 < h := by have := sh.left; omega
  have ap : 0 < A := by omega
  obtain ⟨v,hv,hc⟩ : ∃ v, v ≤ 5 ∧ 5 ≤ col A (i+v) := by
    by_cases hc : 5 ≤ col A i
    · exact ⟨0,by omega,hc⟩
    have a := (same_row (i := i) (j := col A i) ap (Nat.le_refl _)).2
    have b := row_step (i+col A i) ap
    exact ⟨col A i+1,by omega,by rw [← Nat.add_assoc]; omega⟩
  have e' : Matches g h (i+v) (A*d) 6 := by
    intro j hj
    rw [Nat.add_assoc i v j, Nat.add_right_comm i v (A*d), Nat.add_assoc]
    exact e (v+j) (by omega)
  have ct := col_lt (i+v) ap
  obtain ⟨x,lx,ux,ev,hz⟩ := fixed_even sh (Nat.mod_lt ((i+v)/A) hp) ct hc
  apply aligned_at g sh (by omega : x < A) ev hz
  have a := row_equal g (j := col A (i+v)-x) ap e' (by omega) (by omega)
  rwa [show col A (i+v)-(col A (i+v)-x)=x by omega] at a


/-- In a shift of fewer than h rows, an even column can match only
when the clock changes and address 2 jumps to address 4 in its group. -/
private theorem short_jump (g : Clock m A K) (sh : Shape m A h)
    {R d x : Nat} (hd : 0 < d) (dh : d < h) (hx : x < A) (ev : x%2=0)
    (e : color g h (R/h) (R%h) x = color g h ((R+d)/h) ((R+d)%h) x) :
    (R+d)/h = R/h+1 ∧ x%6=4 ∧ live g (R/h) x := by
  have hr := Nat.mod_lt R (show 0 < h by omega)
  have hs := Nat.mod_lt (R+d) (show 0 < h by omega)
  unfold color at e
  rcases two_rows (R := R) dh with ⟨eq,er⟩ | ⟨eq,er⟩
  · rw [eq] at e
    have := slots_inj sh hr hs hx ev (mark_inj g e)
    omega
  · rw [eq] at e
    rcases transition g e with ⟨a,_⟩ | ⟨a,b⟩
    · have := slots_inj sh hr hs hx ev a
      omega
    have x1 := (slot_range sh hr hx).2
    have x2 := (slot_range sh hs hx).2
    unfold jumps at a
    have sy : slot h ((R+d)%h) x = x := by omega
    rw [sy] at a b
    exact ⟨eq,by omega,b⟩

private theorem neighbour (g : Clock m A K) {k r s x y : Nat}
    (hv : live g k x) (hx : x%6=4) (adj : x+1=y ∨ y+1=x)
    (e : color g h k r y = color g h (k+1) s y) : False := by
  obtain ⟨hz,ne⟩ := hv
  unfold zone at hz
  have hy : zone m y := by unfold zone; omega
  have odd : y%2=1 := by omega
  unfold color at e
  rw [slot_odd odd,slot_odd odd] at e
  apply ne
  rw [show x/6=y/6 by omega]
  exact (mark_same g hy e).symm

theorem aligned (g : Clock m A K) (sh : Shape m A h) (i d : Nat)
    (hd : 0 < d) (E : Matches g h i (A*d) (max 2 d)) : h ∣ d := by
  by_cases dl : 11 ≤ d
  · exact aligned_long g sh i d dl E
  have ha : 0 < A := by have := sh.low; omega
  have dh : d < h := by have := sh.left; have := sh.low; have := sh.min; omega
  have hc := col_lt i ha
  have e₀ := row_equal g (j := 0) ha E (by omega) (by omega)
  rw [Nat.sub_zero] at e₀
  by_cases ev : col A i%2 = 0
  · obtain ⟨eq,hx,hv⟩ := short_jump g sh hd dh hc ev e₀
    have e₁ := row_equal g (j := 1) ha E (by omega) (by omega)
    rw [eq] at e₁
    exact (neighbour g hv hx (y := col A i-1) (by omega) e₁).elim
  · have e₁ := row_equal g (j := 1) ha E (by omega) (by omega)
    obtain ⟨eq,hx,hv⟩ := short_jump g sh hd dh (show col A i-1 < A by omega) (by omega) e₁
    rw [eq] at e₀
    exact (neighbour g hv hx (y := col A i) (by omega) e₀).elim

end Grid
