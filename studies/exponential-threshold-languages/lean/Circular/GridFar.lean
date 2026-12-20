import Circular.GridLoc

/-! A repetition shifted by whole batches would force the phase clock to repeat. -/
namespace Grid
variable {m A h K : Nat}

/-- Read an odd column x in the row containing b. Its slot is fixed,
    so equality of symbols gives equality of the corresponding phase. -/
private theorem observe (g : Clock m A K) (sh : Shape m A h) {i d : Nat}
    (E : Matches g h i (A*(h*d)) (h*d+1))
    (b x : Nat) (ib : i ≤ b) (xb : x ≤ col A b) (last : b+col A b ≤ i+h*d+x)
    (hz : zone m x) (ho : x%2=1) :
    g.c (b/A/h+d) (x/6) = g.c (b/A/h) (x/6) := by
  have := sh.low
  have := sh.left
  have ha : 0 < A := by omega
  have hh : 0 < h := by omega
  let j := col A b-x
  have hj := same_row ha (show j ≤ col A b by omega)
  have he := next_match E (b+j-i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ b+j)] at he
  have hc : col A (b+j) = x := by omega
  change color _ _ _ _ (col A (b+j)) =
    color _ _ _ _ (col A (b+j+A*(h*d))) at he
  rw [shift_col,hc,Nat.add_mul_div_left _ _ ha,hj.1,
      Nat.add_mul_div_left _ _ hh,Nat.add_mul_mod_self_left] at he
  unfold color at he
  rw [slot_odd ho] at he
  exact mark_same g hz he.symm

private theorem next_row (A i : Nat) (ha : 0 < A) :
    col A (i+col A i+1) = A-1 := by
  have hh := same_row ha (Nat.le_refl (col A i))
  rcases row_step (i+col A i) ha with h | h <;> omega

/-- Reading column 3 recovers the first group, whose phase never pauses. -/
private theorem anchor (g : Clock m A K) (sh : Shape m A h) {i d : Nat}
    (E : Matches g h i (A*(h*d)) (h*d+1)) (b : Nat)
    (ib : i ≤ b) (xb : 3 ≤ col A b) (last : b+col A b ≤ i+h*d+3) :
    d%4 = 0 := by
  have := sh.min
  have eq := observe g sh E b 3 ib xb last (by unfold zone; omega) (by decide)
  change g.c _ 0 = g.c _ 0 at eq
  rw [g.first,g.first] at eq
  omega

/-- For consecutive batches the match cannot cover two adjacent groups
    in a single row. Choose the +5 column of t and the +3 column of t+1. -/
private theorem neighbors (g : Clock m A K) (sh : Shape m A h) {i : Nat}
    (E : Matches g h i (A*(h*1)) (h*1+1)) (b t : Nat) (ht : t+1 < m)
    (ib : i ≤ b) (xb : 6*t+9 ≤ col A b) (last : b+col A b ≤ i+h+(6*t+5)) :
    False := by
  have low := observe g sh E b (6*t+5) ib (by omega) (by rw [Nat.mul_one]; omega)
    (by unfold zone; omega) (by omega)
  have high := observe g sh E b (6*t+9) ib xb (by rw [Nat.mul_one]; omega)
    (by unfold zone; omega) (by omega)
  rw [show (6*t+5)/6=t by omega] at low
  rw [show (6*t+9)/6=t+1 by omega] at high
  exact (g.next (b/A/h) t ht).elim (fun h => h low) (fun h => h high)

private theorem consecutive (g : Clock m A K) (sh : Shape m A h) (i : Nat)
    (E : Matches g h i (A*(h*1)) (h*1+1)) : False := by
  have := sh.min
  have := sh.low
  have := sh.high
  have := sh.left
  have hl := col_lt i (by omega : 0 < A)
  by_cases hx : col A i < 3
  · have hb := next_row A i (by omega)
    exact neighbors g sh E (i+col A i+1) (m-2) (by omega) (by omega) (by omega) (by omega)
  by_cases near : col A i ≤ h+3
  · have := anchor g sh E i (by omega) (by omega) (by rw [Nat.mul_one]; omega)
    omega
  let t := min ((col A i-9)/6) (m-2)
  exact neighbors g sh E i t (by omega) (by omega) (by omega) (by omega)

private theorem multiple (g : Clock m A K) (sh : Shape m A h) {i d : Nat} (hd : 2 ≤ d)
    (E : Matches g h i (A*(h*d)) (h*d+1)) : d%4 = 0 := by
  have := sh.min
  have := sh.low
  have := sh.left
  have bound := Nat.mul_le_mul_left h hd
  rw [Nat.mul_two] at bound
  have hl := col_lt i (by omega : 0 < A)
  by_cases hx : col A i < 3
  · have hb := next_row A i (by omega)
    exact anchor g sh E (i+col A i+1) (by omega) (by omega) (by omega)
  exact anchor g sh E i (by omega) (by omega) (by omega)

/-- After allowing one row for the initial incomplete row and one for
    the chosen full row, every required batch is still in the window. -/
private theorem room (sh : Shape m A h) {d j : Nat} (hd : 4 ≤ d)
    (hj : j < max 1 (d/A)) : A*(h*j)+2*A ≤ h*d := by
  have := sh.low
  have := sh.min
  have := sh.left
  by_cases hj0 : j = 0
  · have up := Nat.mul_le_mul_left h hd
    rw [hj0,Nat.mul_zero,Nat.mul_zero]
    omega
  have ha : 0 < A := by omega
  have le : (j+1)*A ≤ d := (Nat.le_div_iff_mul_le ha).mp (by omega)
  have hle := Nat.mul_le_mul_left h le
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (h*j) A] at hle
  have hA := Nat.mul_le_mul_right A (by omega : 2 ≤ h)
  omega

theorem far {m A h K : Nat} (g : Clock m A K) (sh : Shape m A h)
    (i d : Nat) (hd : 0 < d) (dk : d < K)
    (E : Matches g h i (A*(h*d)) (h*d+1)) : False := by
  by_cases he : d = 1
  · subst d
    exact consecutive g sh i E
  have hm := multiple g sh (by omega : 2 ≤ d) E
  have d4 : 4 ≤ d := by omega
  have := sh.low
  have := sh.left
  have ha : 0 < A := by omega
  have hh : 0 < h := by omega
  let b := i+col A i+1
  have hb : col A b = A-1 := next_row A i ha
  have hl := col_lt i ha
  apply g.avoid (b/A/h) d hd dk
  intro j hj t ht
  have bound := room sh d4 hj
  have hc : col A (b+A*(h*j)) = A-1 := (shift_col b (h*j)).trans hb
  have eq := observe g sh E (b+A*(h*j)) (6*t+3) (by omega) (by omega)
      (by omega) (by unfold zone; omega) (by omega)
  rw [Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ hh,show (6*t+3)/6=t by omega] at eq
  exact eq

end Grid
