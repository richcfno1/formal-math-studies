import Intermediate.IGridSeam
import Circular.GridLoc

/-! Comparisons in any interval of ordinary batches. There is no
periodicity assumption on the permutations in this interval. -/
namespace IGrid
variable {α : Type}

structure Regular (m A h B : Nat) (P : Nat → Nat → α)
    (mask : Nat → Nat → Bool) (k D : Nat) : Prop where
  inj : ∀ u x y, x≤A → y≤A → P u x=P u y → x=y
  step : ∀ u x, k ≤ u → u < k+D → x≤A →
    P (u+1) x=P u (if mask u (x/6) then spin m x else x)
  evens : ∀ k t, t<m → t%2=0 → mask k t=true

def regularWord (P : Nat → Nat → α) (A h i : Nat) :=
  P (i/A/h) (slot A h (i/A%h) (A-1-i%A))

namespace Regular
variable {m A h B k D : Nat} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h) (hb : B=A*h)

private theorem fixed_spin {x : Nat} (hx : ¬ Grid.zone m x) : spin m x=x := by
  unfold Grid.zone at hx
  unfold spin
  repeat' first | omega | split

theorem unclamp {x y : Nat} (hx : x < A ∨ x+2 = 2*h)
    (hy : y < A ∨ y+2 = 2*h) (e : min A x = min A y) : x = y := by omega

include G in
theorem fixed {a b x y : Nat} (lo : k ≤ a) (ab : a ≤ b) (hi : b ≤ k+D)
    (hx : x ≤ A) (hy : y ≤ A) (hz : ¬Grid.zone m x) (e : P a x=P b y) : x=y := by
  have keep (d : Nat) (hd : a+d ≤ k+D) : P (a+d) x = P a x := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [←Nat.add_assoc,G.step _ _ (by omega) (by omega) hx,fixed_spin hz,ite_self]
      exact ih (by omega)
  have same := keep (b-a) (by omega)
  rw [Nat.add_sub_of_le ab] at same
  exact G.inj b _ _ hx hy (same.trans e)

def addr (A h i : Nat) := Grid.slot h (i/A%h) (Grid.col A i)

include G sh hb in
theorem fixedRead {x y : Nat} (lo : k*B ≤ x) (le : x ≤ y)
    (hi : y < (k+D+1)*B) (hz : ¬ Grid.zone m (addr A h x))
    (eq : regularWord P A h x = regularWord P A h y) : addr A h x = addr A h y := by
  have := sh.low
  have := sh.left
  have hA : 0<A := by omega
  have hh : 0<h := by omega
  have hB : 0<B := hb.symm ▸ Nat.mul_pos hA hh
  have lower := (Nat.le_div_iff_mul_le hB).mpr lo
  have upper := (Nat.div_lt_iff_lt_mul hB).mpr hi
  change P (x/A/h) (min A (addr A h x)) = P (y/A/h) (min A (addr A h y)) at eq
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb] at eq
  have hm : ¬ Grid.zone m (min A (addr A h x)) := by unfold Grid.zone at *;omega
  exact unclamp
    (Grid.slot_range sh (Nat.mod_lt _ hh) (Grid.col_lt x hA)).1
    (Grid.slot_range sh (Nat.mod_lt _ hh) (Grid.col_lt y hA)).1
    (G.fixed lower (Nat.div_le_div_right le) (by omega)
      (Nat.min_le_left _ _) (Nat.min_le_left _ _) hm eq)

include sh in
/-- Within seven positions there is an odd, fixed column. -/
theorem fixedOdd (i : Nat) :
    ∃ j, j ≤ 6 ∧ Grid.col A (i+j)%2 = 1 ∧ ¬ Grid.zone m (Grid.col A (i+j)) := by
  have := sh.min
  have := sh.low
  have ha : 0 < A := by omega
  by_cases zero : Grid.col A i = 0
  · have h1 : Grid.col A (i+1) = A-1 := by
      rcases Grid.row_step i ha with h|h <;> omega
    by_cases odd : (A-1)%2 = 1
    · exact ⟨1,by decide,by omega,by unfold Grid.zone; omega⟩
    · have h2 := Grid.same_row (i:=i+1) ha (show 1 ≤ Grid.col A (i+1) by omega)
      have hh := h2.2
      rw [show i+1+1 = i+2 by omega] at hh
      exact ⟨2,by decide,by omega,by unfold Grid.zone; omega⟩
  let j := (Grid.col A i - 1)%6
  have hj := Grid.same_row (i:=i) ha (show j ≤ Grid.col A i by omega)
  exact ⟨j,by omega,by omega,by unfold Grid.zone; omega⟩

theorem divide {a d c : Nat} (e : a%c=(a+d)%c) : c ∣ d := by
  obtain ⟨x,y,eq⟩ := Nat.mod_eq_mod_iff.mp e
  rw [show d = x*c-y*c by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

include G sh hb in
theorem colDiv (i p : Nat) (lo : k*B ≤ i) (hi : i+p+7 ≤ (k+D+1)*B)
    (e : ∀ j, j < 7 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    A ∣ p := by
  have := sh.low
  have := sh.left
  obtain ⟨j,hj,odd,hz⟩ := fixedOdd sh i
  have eq := e j (by omega)
  rw [Nat.add_right_comm] at eq
  have fixedL : addr A h (i+j) = Grid.col A (i+j) := Grid.slot_odd odd _ _
  have he := G.fixedRead sh hb (by omega) (by omega) (by omega) (by rwa [fixedL]) eq
  rw [fixedL] at he
  have par := (Grid.slot_range sh (Nat.mod_lt ((i+j+p)/A) (by omega : 0<h))
    (Grid.col_lt (i+j+p) (by omega : 0<A))).2.1
  change addr A h (i+j+p)%2 = _ at par
  have fixedR : addr A h (i+j+p) = Grid.col A (i+j+p) := Grid.slot_odd (by omega) _ _
  apply divide (a:=i+j)
  have := Nat.mod_lt (i+j) (by omega : 0<A)
  have := Nat.mod_lt (i+j+p) (by omega : 0<A)
  unfold Grid.col at *
  omega

end Regular
end IGrid
