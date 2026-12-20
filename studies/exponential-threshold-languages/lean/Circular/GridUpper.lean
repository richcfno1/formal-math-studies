import Circular.GridAligned
import Circular.GridOff
import Circular.GridFar

/-! Passage from phases to an arbitrarily long circular threshold word. -/
namespace Grid
variable {m A h K : Nat}

/-- A row is read in descending order. Find a fixed odd column within
    the next seven letters, possibly at the beginning of the next row. -/
private theorem marker (sh : Shape m A h) (i : Nat) :
    ∃ j, j ≤ 6 ∧ col A (i+j)%2 = 1 ∧ ¬ zone m (col A (i+j)) := by
  have := sh.min
  have := sh.low
  have ha : 0 < A := by omega
  by_cases zero : col A i = 0
  · have h1 : col A (i+1) = A-1 := by
      rcases row_step i ha with h|h <;> omega
    by_cases odd : (A-1)%2 = 1
    · exact ⟨1,by decide,by omega,by unfold zone; omega⟩
    · have h2 := same_row (i:=i+1) ha (show 1 ≤ col A (i+1) by omega)
      have hh := h2.2
      rw [show i+1+1 = i+2 by omega] at hh
      exact ⟨2,by decide,by omega,by unfold zone; omega⟩
  let j := (col A i - 1)%6
  have hj := same_row (i:=i) ha (show j ≤ col A i by omega)
  exact ⟨j,by omega,by omega,by unfold zone; omega⟩

/-- A fixed odd slot can be matched only in the same column of a row. -/
private theorem marker_align (g : Clock m A K) (sh : Shape m A h) (a b : Nat)
    (eq : word g h a = word g h b) (odd : col A a % 2 = 1)
    (hz : ¬zone m (col A a)) : col A a = col A b := by
  have := sh.low
  have := sh.left
  change mark _ _ (slot _ _ (col A a)) = mark _ _ (slot _ _ (col A b)) at eq
  rw [slot_odd odd] at eq
  have es := mark_fixed g eq hz
  have parity := (slot_range sh (r:=b/A%h) (Nat.mod_lt _ (by omega : 0<h))
    (col_lt b (by omega : 0<A))).2.1
  have hb : col A b%2=1 := by omega
  rwa [slot_odd hb] at es

private theorem off_long (g : Clock m A K) (sh : Shape m A h)
    (i d v : Nat) (hv : 0 < v) (hv' : v < A) (hd : 6 ≤ d)
    (E : Matches g h i (A*d+v) (d+1)) : False := by
  obtain ⟨j,hj,odd,hz⟩ := marker sh i
  have eq := next_match E j (by omega)
  rw [←Nat.add_assoc] at eq
  have he := marker_align g sh _ _ eq odd hz
  rcases offset (i+j) d v hv' with h|h <;> omega

/-- At most one out-of-range slot can occur. Giving it the last
    alphabet symbol preserves equality and inequality of colors. -/
private theorem unclamp (g : Clock m A K) (sh : Shape m A h) (i j : Nat)
    (eq : min (word g h i) A = min (word g h j) A) : word g h i = word g h j := by
  have := word_small g sh i
  have := word_small g sh j
  omega

def letter (g : Clock m A K) (h i : Nat) : Fin (A+1) :=
  ⟨min (word g h i) A, by omega⟩

theorem atClock (g : Clock m A K) (sh : Shape m A h)
    (i r p : Nat) (hr : r ≤ A*(h*K)) (hp : 0 < p) (_hpr : p ≤ r)
    (eq : ∀ j, j+p < r → letter g h (i+j) = letter g h (i+p+j)) :
    A*r ≤ (A+1)*p := by
  have ha : 0 < A := by have := sh.low; omega
  let d := p/A
  let v := p%A
  have decomp : A*d+v = p := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div p A
  have hv : v < A := Nat.mod_lt _ ha
  by_cases long : p+d < r
  · have E : Matches g h i (A*d+v) (d+1) := by
      intro j hj
      rw [decomp]
      exact unclamp g sh _ _ (congrArg Fin.val (eq j (by omega)))
    by_cases zv : v = 0
    · rw [zv,Nat.add_zero] at E decomp
      have hd : 0 < d := by
        by_cases h0 : d=0
        · rw [h0,Nat.mul_zero] at decomp
          omega
        exact Nat.pos_of_ne_zero h0
      obtain ⟨t,ht⟩ := aligned g sh i d hd E
      rw [ht] at E decomp
      have htpos : 0 < t := by
        by_cases h0 : t=0
        · rw [h0,Nat.mul_zero] at ht
          omega
        omega
      have htk : t < K := by
        by_cases le : K ≤ t
        · have := Nat.mul_le_mul_left A (Nat.mul_le_mul_left h le)
          omega
        omega
      exact False.elim (far g sh i t htpos htk E)
    by_cases sm : d ≤ 5
    · exact False.elim (off g sh i d v (by omega) hv sm E)
    exact False.elim (off_long g sh i d v (by omega) hv (by omega) E)
  · have hb := Nat.mul_le_mul_left A (show r ≤ p+d by omega)
    rw [Nat.mul_add] at hb
    rw [Nat.add_mul,Nat.one_mul]
    omega

end Grid
