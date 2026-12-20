import Five.Checks
import Limit.Lists

namespace Five
open Uniform LimitWords

abbrev Letter := Fin 5
abbrev Source := Fin 6

def digit (a b c : Bool) : Letter :=
  if c then 4 else if b then (if a then 3 else 2) else (if a then 1 else 0)

def bits (x : Letter) : Bool × Bool × Bool :=
  (x.val.testBit 0, x.val.testBit 1, x.val.testBit 2)

theorem spec : ∀ a b c : Bool, (c && (a || b)) = false →
    bits (digit a b c) = (a,b,c) := by decide

theorem recover : ∀ x : Letter, digit (bits x).1 (bits x).2.1 (bits x).2.2 = x := by decide

def Block.read (u : Block) (i : Nat) :=
  digit (u.a.testBit i) (u.b.testBit i) (u.c.testBit i)

def Block.valid (u : Block) : Bool :=
  ((u.c &&& (u.a ||| u.b)) &&& low u.len) == 0

theorem Block.proj {u : Block} (ok : u.valid = true) {i : Nat} (hi : i < u.len) :
    bits (u.read i) = (u.a.testBit i,u.b.testBit i,u.c.testBit i) := by
  have e := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp ok)
  simp only [Nat.testBit_or, Nat.testBit_and, bit_low, decide_eq_true hi, Bool.and_true,
    Nat.zero_testBit] at e
  exact spec _ _ _ e

theorem bit_splice_left (n x y i : Nat) (hi : i < n) :
    (splice n x y).testBit i = x.testBit i := by
  simp [splice, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, bit_low, hi,
    show ¬ i ≥ n by omega]

theorem bit_splice_right (n x y i : Nat) :
    (splice n x y).testBit (n+i) = y.testBit i := by
  simp [splice, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, bit_low, show ¬ n+i<n by omega]

theorem left (x y : Block) (i : Nat) (hi : i < x.len) :
    (join x y).read i = x.read i := by
  simp only [Block.read, join, bit_splice_left _ _ _ _ hi]

theorem right (x y : Block) (i : Nat) :
    (join x y).read (x.len+i) = y.read i := by
  simp only [Block.read, join, bit_splice_right]

theorem spread_off {d : Nat} (i k fuel : Nat)
    (zero : ∀ j, j ≤ k → d.testBit (i+j) = false) :
    (spread d k fuel).testBit i = false := by
  induction fuel generalizing i k with
  | zero => exact zero 0 (by omega)
  | succ f ih =>
    rw [spread]
    split
    · exact zero 0 (by omega)
    rw [Nat.testBit_or, Nat.testBit_shiftRight, ih i _ (fun j hj => zero j (by omega)),
      ih (k-k/2+i) _ (fun j hj => by
        rw [show k-k/2+i+j = i+(k-k/2+j) by omega]
        exact zero _ (by omega))]
    rfl

theorem repeated {u : Block} {i p k : Nat} (ok : u.valid = true)
    (fit : i+p+k < u.len) (per : ∀ j, j ≤ k → u.read (i+j) = u.read (i+p+j)) :
    (spread (u.difference p) k 15).testBit i = false := by
  apply spread_off
  intro j hj
  have e := congrArg bits (per j hj)
  rw [Block.proj ok (by omega), Block.proj ok (by omega)] at e
  simp only [Prod.mk.injEq] at e
  simp only [Block.difference, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight,
    show p+(i+j) = i+p+j by omega, e.1, e.2.1, e.2.2]
  simp

theorem no_short {x y : Block} {i p t : Nat} (ok : (join x y).valid = true)
    (cert : Range x y 1 t) (hi : i < x.len) (hp : 0 < p) (ht : p < t)
    (fit : i+p+last p < (join x y).len) :
    ¬ (∀ j, j ≤ last p → (join x y).read (i+j) = (join x y).read (i+p+j)) := by
  intro h
  have e := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp (cert p hp ht))
  simp only [Nat.testBit_and, bit_low, decide_eq_true hi, repeated ok fit h] at e
  contradiction

/-- Occurrences of a literal list of letters. A terminal spare bit enforces
that the full occurrence is inside the finite piece. -/
def pick (n d : Nat) (b : Bool) : Nat := if b then d &&& low n else low n ^^^ (d &&& low n)

def select (u : Block) (v : Letter) : Nat :=
  pick u.len u.a (bits v).1 &&& pick u.len u.b (bits v).2.1 &&& pick u.len u.c (bits v).2.2

theorem pick_spec (n d : Nat) (v : Bool) (i : Nat) :
    (pick n d v).testBit i = true ↔ i < n ∧ d.testBit i = v := by
  by_cases h : i < n <;> cases v <;>
    simp [pick, Nat.testBit_and, Nat.testBit_xor, bit_low, h]

theorem select_spec (u : Block) (v : Letter) (i : Nat)
    (h : (select u v).testBit i = true) : u.read i = v := by
  simp only [select, Nat.testBit_and, Bool.and_eq_true, pick_spec] at h
  rw [Block.read, h.1.1.2, h.1.2.2, h.2.2, recover]

theorem select_on {u : Block} {i : Nat} (ok : u.valid = true) (hi : i < u.len) :
    (select u (u.read i)).testBit i = true := by
  simp only [select, Nat.testBit_and, Bool.and_eq_true, pick_spec, Block.proj ok hi, hi,
    and_self]

def hits (u : Block) : Word 5 → Nat
  | [] => low u.len
  | v::vs => select u v &&& (hits u vs >>> 1)

theorem hits_spec {u : Block} {i : Nat} {w : Word 5} (ok : (hits u w).testBit i = true) :
    i+w.length < u.len ∧ ∀ j : Fin w.length, u.read (i+j.val) = w[j] := by
  induction w generalizing i with
  | nil => simp [hits, bit_low] at ok; simp [ok]
  | cons v vs ih =>
    simp only [hits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at ok
    obtain ⟨fit, hj⟩ := ih ok.2
    refine ⟨by simp; omega, ?_⟩
    rintro ⟨j, lt⟩
    cases j with
    | zero => exact select_spec _ _ _ ok.1
    | succ k =>
      have h := hj ⟨k, by simpa using lt⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem seg_eq {u : Block} {i : Nat} {w : Word 5} (ok : (hits u w).testBit i = true)
    {f : Stream 5} {b : Nat} (read : ∀ j, j < u.len → f (b+j) = u.read j) :
    seg f (b+i) w.length = w := by
  obtain ⟨fit, h⟩ := hits_spec ok
  apply List.ext_getElem
  · simp
  intro j _ hj
  simp only [seg, List.getElem_ofFn, Nat.add_assoc]
  exact (read _ (by omega)).trans (h ⟨j,hj⟩)

end Five
