import URT.Small.Decode

namespace URT.Small

theorem bit_low (n i : Nat) : (low n).testBit i = decide (i < n) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem bit_packed {q : Nat} (hq : 0 < q) (f : Nat → Nat) (k i : Nat) :
    (packed q f k).testBit i =
      (decide (i/q < k) && (f (i/q)).testBit (i%q)) := by
  induction k with
  | zero => simp [packed]
  | succ k ih =>
    rw [packed, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_and, bit_low]
    have lt : i/q < k ↔ i < q*k := by rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm k]
    have ls : i/q < k+1 ↔ i < q*k+q := by
      rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm (k+1), Nat.mul_succ]
    by_cases h : i/q < k
    · simp [h, show i/q < k+1 by omega, show ¬ i ≥ q*k by omega]
    by_cases e : i/q = k
    · have he : i-q*k = i%q := by
        have ht := Nat.div_add_mod i q
        rw [e] at ht
        omega
      simp [e, he, show i ≥ q*k by omega, Nat.mod_lt i hq]
    · simp [h, show ¬ i/q < k+1 by omega, show ¬ i-q*k < q by omega]


theorem member (x : Bool) : x ∈ both := by cases x <;> simp [both]

theorem indexLeft {a b : Nat} (pos : 0 < b) (i : Nat) (h : i < b*a) :
    i/b < a := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])

namespace Rule

variable {c : Rule} {u : Bits} {i p r : Nat}

theorem Allowed.pos (h : c.Allowed) : 0 < c.n := by have := h.width; omega

theorem position (h : c.Allowed) (v : Bits) (b j : Nat) (e : j<c.n) :
    c.apply v (c.n*b+j) = c.tile (v b) j := by
  rw [apply,Nat.mul_add_div h.pos,Nat.div_eq_of_lt e,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt e]

theorem pairAt (h : c.Allowed) (v : Bits) (b j : Nat) (e : j<c.n*2) :
    c.apply v (c.n*b+j) = c.apply (two (v b) (v (b+1))) j := by
  have a := indexLeft h.pos j e
  unfold apply two
  rw [Nat.mul_add_div h.pos,Nat.mul_add_mod]
  have small (x : Nat) (b : x < 2) : x=0 ∨ x=1 := by omega
  rcases small _ a with f|f <;> simp [f]

theorem slide (h : c.Allowed) (v : Bits) (i j : Nat) (e : j ≤ c.n) :
    c.apply v (i+j) = c.apply (two (v (i/c.n)) (v (i/c.n+1))) (i%c.n+j) := by
  have := Nat.mod_lt i h.pos
  rw [← pairAt h _ _ _ (by omega),← Nat.add_assoc,Nat.div_add_mod]

def side (z : Bool) (a : Sym) : Bool := if z then a.2 else a.1

theorem halfAt (h : c.Allowed) (v : Bits) (i j : Nat) (z : Bool) :
    (c.half z (v (i/c.n)) (v (i/c.n+1)) (i%c.n)).testBit j =
    (side z (c.apply v (i+j)) && decide (j<c.n)) := by
  rw [half,Nat.testBit_and,Nat.testBit_shiftRight,bit_low]
  by_cases a : j<c.n
  · have := Nat.mod_lt i h.pos
    rw [bit_packed h.pos,decide_eq_true (indexLeft h.pos (i%c.n+j) (by omega : i%c.n+j<c.n*2)),
      Bool.true_and,slide h v i j (by omega)]
    cases z <;> rfl
  simp [a]

theorem exactSlot (h : c.Allowed) (v : Bits) (i : Nat) :
    c.slot (c.tag (v (i/c.n)) (v (i/c.n+1)) (i%c.n)) = i%c.n := by
  have m := List.all_eq_true.mp (List.all_eq_true.mp h.sync _ (member (v (i/c.n))))
    _ (member (v (i/c.n+1)))
  exact beq_iff_eq.mp (List.all_eq_true.mp m _ (List.mem_range.mpr (Nat.mod_lt i h.pos)))

theorem align (h : c.Allowed) (e : c.n ≤ r) (m : Fwd (c.apply u) i p r) :
    p = c.n*(p/c.n) := by
  have bit (z : Bool) : c.half z (u (i/c.n)) (u (i/c.n+1)) (i%c.n) =
      c.half z (u ((i+p)/c.n)) (u ((i+p)/c.n+1)) ((i+p)%c.n) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [halfAt h u i,halfAt h u (i+p)]
    by_cases a : j<c.n
    · rw [m _ (by omega)]
    simp [a]
  have f := exactSlot h u (i+p)
  rw [tag,← bit false,← bit true,← tag,exactSlot h u i] at f
  have a := Nat.mod_lt i h.pos
  have b := Nat.mod_lt p h.pos
  have d := Nat.div_add_mod p c.n
  rw [Nat.add_mod] at f
  by_cases z : i%c.n+p%c.n<c.n
  · rw [Nat.mod_eq_of_lt z] at f
    omega
  rw [Nat.mod_eq_sub_mod (show c.n ≤ i%c.n+p%c.n by omega),
    Nat.mod_eq_of_lt (show i%c.n+p%c.n-c.n<c.n by omega)] at f
  omega

theorem push (h : c.Allowed) (m : Fwd u i p r) :
    Fwd (c.apply u) (c.n*i) (c.n*p) (c.n*r) := by
  intro j b
  rw [apply,apply,← Nat.mul_add,Nat.mul_add_div h.pos,Nat.mul_add_div h.pos,
    Nat.mul_add_mod,Nat.mul_add_mod,m _ (indexLeft h.pos j b)]

theorem down (h : c.Allowed) (m : Fwd (c.apply u) i (c.n*p) r) :
    Fwd u (i/c.n) p (r/c.n) := by
  intro j a
  have e : c.n*(j+1) ≤ r := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h.pos).mp a
  rw [Nat.mul_succ] at e
  have v := Nat.mod_lt i h.pos
  let x := c.n*j+c.n-1-i%c.n
  have q : i+x=c.n*(i/c.n+j)+(c.n-1) := by
    rw [Nat.mul_add]
    have := Nat.div_add_mod i c.n
    unfold x
    omega
  have w := m x (by unfold x; omega)
  rw [show i+c.n*p+x=c.n*(i/c.n+p+j)+(c.n-1) by
        rw [Nat.mul_add,Nat.mul_add]
        rw [Nat.mul_add] at q
        omega,
    q,position h _ _ _ (by omega),position h _ _ _ (by omega)] at w
  cases l : u (i/c.n+j) <;> cases v : u (i/c.n+p+j)
  · rfl
  · rw [l,v] at w; exact (h.last w).elim
  · rw [l,v] at w; exact (h.last w.symm).elim
  rfl

end Rule

end URT.Small
