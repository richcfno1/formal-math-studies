import Five.Bits

namespace Five
open Uniform LimitWords

/-- A marker starts at a grid point, except for the rightmost marker
which is moved left to end exactly at the end of the block. -/
def markAt (u : Block) (H j : Nat) := min (j*H) (u.len-H)

def probes (z u : Block) (k n : Nat) : List Nat → Nat
  | [] => low n
  | d::ds => (select z (u.read (k+d)) >>> d) &&& probes z u k n ds

theorem probes_on {z u : Block} {k n i H : Nat} (ok : z.valid = true) (hi : i < n)
    (fit : i+H ≤ z.len) (ds : List Nat) (small : ∀ d ∈ ds, d < H)
    (matchH : ∀ d, d < H → u.read (k+d) = z.read (i+d)) :
    (probes z u k n ds).testBit i = true := by
  induction ds with
  | nil => simp [probes, bit_low, hi]
  | cons d ds ih =>
    have hd := small d (by simp)
    simp only [probes, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm d i,
      matchH d hd, select_on ok (by omega : i+d < z.len), Bool.true_and]
    exact ih (fun t ht => small t (by simp [ht]))

def markerTest (H : Nat) (ds : List Nat) (u x y : Block) (same : Bool) : Bool :=
  (List.range 13).all fun j =>
    let k := markAt u H j
    probes (join x y) u k x.len ds == (if same then (1 <<< k : Nat) else 0)

theorem locate {H : Nat} {ds : List Nat} {u x y : Block} {same : Bool}
    (ok : (join x y).valid = true) (small : ∀ d ∈ ds, d < H)
    (test : markerTest H ds u x y same = true)
    {j i : Nat} (hj : j < 13) (hi : i < x.len) (fit : i+H ≤ (join x y).len)
    (h : ∀ d, d < H → u.read (markAt u H j+d) = (join x y).read (i+d)) :
    same = true ∧ i = markAt u H j := by
  have e := beq_iff_eq.mp (List.all_eq_true.mp test j (List.mem_range.mpr hj))
  have hit := probes_on ok hi fit ds small h
  rw [e] at hit
  cases same
  · simp at hit
  · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow] at hit
    exact ⟨rfl, by omega⟩

/-- A table of literal factors allows exactly the prescribed equality cases. -/
def allow (z : Block) (len : Nat) : List (Word 5) → Nat
  | [] => 0
  | w::ws => (if w.length = len then hits z w else 0) ||| allow z len ws

theorem in_table {z : Block} {len i : Nat} {ws : List (Word 5)}
    (h : (allow z len ws).testBit i = true) :
    ∃ w ∈ ws, w.length = len ∧ (hits z w).testBit i = true := by
  induction ws with
  | nil => simp [allow] at h
  | cons w ws ih =>
    simp only [allow, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · exact ⟨w, by simp, by assumption, h⟩
      · simp at h
    obtain ⟨v,m,eq,ok⟩ := ih h
    exact ⟨v, by simp [m], eq, ok⟩

def tableTest (x y : Block) (ws : List (Word 5)) (p : Nat) : Bool :=
  let z := join x y
  ((spread (z.difference p) (p/4-1) 15 ||| allow z (p+p/4) ws) &&& low x.len) == low x.len

theorem listed {x y : Block} {p i : Nat} {ws : List (Word 5)}
    (ok : (join x y).valid = true) (test : tableTest x y ws p = true)
    (hi : i < x.len) (fit : i+p+(p/4-1) < (join x y).len)
    (per : ∀ j, j ≤ p/4-1 → (join x y).read (i+j) = (join x y).read (i+p+j)) :
    ∃ w ∈ ws, w.length = p+p/4 ∧ (hits (join x y) w).testBit i = true := by
  have e := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp test)
  simp only [Nat.testBit_and, Nat.testBit_or, repeated ok fit per, bit_low,
    decide_eq_true hi, Bool.and_true, Bool.false_or] at e
  exact in_table e

def represented (x : Block) (ws : List (Word 5)) : Bool :=
  ws.all fun w => hits x w != 0

theorem occurrence {x : Block} {ws : List (Word 5)} (ok : represented x ws = true)
    {w : Word 5} (m : w ∈ ws) : ∃ i, (hits x w).testBit i = true := by
  have h := bne_iff_ne.mp (List.all_eq_true.mp ok w m)
  apply Classical.byContradiction
  intro no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (fun e => no ⟨i,e⟩)

end Five
