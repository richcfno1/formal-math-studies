import Intermediate.IGridTokenOrdinaryShort

/-! In an ordinary interval eleven consecutive matching positions
force an integral batch displacement. If one of the moving groups
has a changed odd slot inside the comparison, that is impossible. -/
namespace IGrid
variable {m A h B k D : Nat} {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}

namespace Regular
open Grid

private theorem two_step (sh : Shape m A h) {r x : Nat} (hr : r < h)
    (hx : x+2 < A) (he : x%2=0) :
    Grid.slot h r (x+2) = Grid.slot h r x+2 ∨ Grid.slot h r (x+2) = 0 := by
  have := sh.left
  have a := slot_range sh hr (show x < A by omega)
  have b := slot_range sh hr hx
  omega

/-- The six-column argument of Circular.GridAligned, using only the
row geometry, so no global clock or periodicity is required. -/
private theorem fixed_even (sh : Shape m A h) {r c : Nat}
    (hr : r < h) (hc : c < A) (hl : 5 ≤ c) :
    ∃ x, x ≤ c ∧ c ≤ x+5 ∧ x%2=0 ∧ ¬zone m (Grid.slot h r x) := by
  let x := 2*((c-4)/2)
  have e : x%2=0 := by unfold x; omega
  have hi : x+4 ≤ c := by unfold x; omega
  have lo : c ≤ x+5 := by unfold x; omega
  have ev := (slot_range sh hr (show x < A by omega)).2.1
  have a := two_step sh hr (show x+2 < A by omega) e
  have b := two_step sh hr (show x+2+2 < A by omega) (by omega)
  by_cases z : zone m (Grid.slot h r x)
  · by_cases y : zone m (Grid.slot h r (x+2))
    · refine ⟨x+2+2,by omega,by omega,by omega,?_⟩
      unfold zone at *
      omega
    · exact ⟨x+2,by omega,by omega,by omega,y⟩
  · exact ⟨x,by omega,lo,e,z⟩

theorem fixedEven (sh : Shape m A h) (i : Nat) :
    ∃ j, j < 11 ∧ col A (i+j)%2=0 ∧ ¬zone m (addr A h (i+j)) := by
  have ha : 26 ≤ A := by have := sh.min; have := sh.low; omega
  have hp : 0 < h := by have := sh.left; omega
  have ap : 0 < A := by omega
  obtain ⟨v,hv,hc⟩ : ∃ v, v ≤ 5 ∧ 5 ≤ col A (i+v) := by
    by_cases hc : 5 ≤ col A i
    · exact ⟨0,by omega,hc⟩
    have a := (same_row (i := i) (j := col A i) ap (Nat.le_refl _)).2
    have b := row_step (i+col A i) ap
    exact ⟨col A i+1,by omega,by rw [← Nat.add_assoc]; omega⟩
  obtain ⟨x,lx,ux,ev,hz⟩ := fixed_even sh
    (Nat.mod_lt ((i+v)/A) hp) (col_lt (i+v) ap) hc
  let r := col A (i+v)-x
  obtain ⟨e1,e2⟩ := same_row (i:=i+v) (j:=r) ap (by omega)
  refine ⟨v+r,by omega,?_⟩
  rw [←Nat.add_assoc,addr,show col A (i+v+r) = x by omega,e1]
  exact ⟨ev,hz⟩

end Regular

theorem regular_align (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    (hb : B=A*h) (i p : Nat) (hp : 0<p)
    (lo : k*B≤i) (hi : i+p+11 ≤ (k+D+1)*B)
    (e : ∀ j, j < 11 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    B ∣ p := by
  have := sh.low
  have := sh.left
  have hA : 0<A := by omega
  have hh : 0<h := by omega
  obtain ⟨d,hd⟩ := G.colDiv sh hb i p lo (by omega) (fun j hj => e j (by omega))
  obtain ⟨j,hj,even,hz⟩ := Regular.fixedEven sh i
  have pair := e j hj
  rw [Nat.add_right_comm] at pair
  have slots := G.fixedRead sh hb (by omega) (by omega) (by omega) hz pair
  rw [hd,Regular.addr,Regular.addr,Grid.shift_col,Nat.add_mul_div_left _ _ hA] at slots
  have col := Grid.col_lt (i+j) hA
  have h1 := (Grid.slot_range sh (Nat.mod_lt ((i+j)/A) hh) col).2.2
  have h2 := (Grid.slot_range sh (Nat.mod_lt ((i+j)/A+d) hh) col).2.2
  have r1 := Nat.mod_lt ((i+j)/A) hh
  have r2 := Nat.mod_lt ((i+j)/A+d) hh
  have rows : (i+j)/A%h = ((i+j)/A+d)%h := by omega
  rw [hb,hd]
  exact Nat.mul_dvd_mul_left A (Regular.divide rows)

theorem regular_fail (_G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    (hb : B=A*h) (i p s : Nat) (lo : k*B≤i) (hi : i+p+s ≤ (k+D+1)*B)
    (e : ∀ j, j < s → regularWord P A h (i+j) = regularWord P A h (i+p+j))
    (u d : Nat) (hu : u < m) (pe : p=B*d)
    (move : ∀ a, k≤a → a+d≤k+D → P a (6*u+3) ≠ P (a+d) (6*u+3))
    (hit : ∃ j, j<s ∧ A-1-(i+j)%A=6*u+3) : False := by
  have := sh.low
  have := sh.left
  have ha : 0<A := by omega
  have hh : 0<h := by omega
  have bp : 0<B := hb.symm ▸ Nat.mul_pos ha hh
  obtain ⟨j,hj,he⟩ := hit
  have pair := e j hj
  have mod : (i+j+p)%A=(i+j)%A := by rw [pe,hb,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have div : (i+j+p)/B = (i+j)/B+d := by rw [pe,Nat.add_mul_div_left _ _ bp]
  have lower := (Nat.le_div_iff_mul_le bp).mpr (show k*B ≤ i+j by omega)
  have upper := (Nat.div_lt_iff_lt_mul bp).mpr (show i+j+p < (k+D+1)*B by omega)
  rw [div] at upper
  apply move ((i+j)/B) lower (by omega)
  have odd : (6*u+3)%2=1 := by omega
  rw [Nat.add_right_comm,regularWord,regularWord,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb,div,mod,he,
    slot,slot,Grid.slot_odd odd,Grid.slot_odd odd,Nat.min_eq_right (by omega : 6*u+3≤A)] at pair
  exact pair

end IGrid
