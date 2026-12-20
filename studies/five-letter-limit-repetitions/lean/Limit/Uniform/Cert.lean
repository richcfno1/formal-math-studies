import Limit.Uniform.Core
import Limit.Uniform.Mask

namespace Uniform
open LimitWords

/-- Bits in a packed concatenation, with a fixed width for every block. -/
def packed (q : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => packed q f k ||| ((f k &&& low q) <<< (q*k))

def bitPair (x y : Bool) : Bits := fun i => if i = 0 then x else y

def binary := [false,true]

namespace Config

def pack (c : Config) (u : Bits) := packed c.q (fun i => c.word (u i))

def tag (c : Config) (i : Nat) (x y : Bool) : Nat :=
  (c.pack (bitPair x y) 2 >>> i) &&& low c.q

/-- A block never occurs strictly inside a pair of blocks. -/
def syncTest (c : Config) : Bool :=
  (List.range c.q).all fun i =>
    i == 0 || (binary.all fun x => binary.all fun y => binary.all fun z =>
      c.tag i x y != c.tag 0 z z)

def avoids (u : Bits) (L : Nat) : Bool :=
  (List.range L).all fun i => u i || u (i+1)

def avoidsTest (c : Config) : Bool :=
  avoids c.base c.m &&
  (binary.all fun x => binary.all fun y =>
    if x || y then avoids (c.expand (bitPair x y)) c.q else true)

def limit (c : Config) := c.a * (c.a + 2*c.q)

def baseTest (c : Config) (ps : List Plane) : Bool :=
  sample ps c.a (packed 1 (fun i => (c.base i).toNat) (3*c.m)) (3*c.m) c.m c.m

def firstTest (c : Config) (ps : List Plane) : Bool :=
  sample ps c.a (c.pack c.base (3*c.m)) (c.q*(3*c.m)) (c.q*c.m) (c.q*c.m)

def pairTest (c : Config) (x y : Bool) (ps : List Plane) : Bool :=
  sample ps c.a (c.pack (c.expand (bitPair x y)) (2*c.q)) (c.q*(2*c.q))
    (c.q*c.q) c.limit

structure Checked (c : Config) : Prop where
  alg : c.Algebra
  sync : c.syncTest = true
  avoids : c.avoidsTest = true
  base : ∃ ps, c.baseTest ps = true
  first : ∃ ps, c.firstTest ps = true
  pair01 : ∃ ps, c.pairTest false true ps = true
  pair10 : ∃ ps, c.pairTest true false ps = true
  pair11 : ∃ ps, c.pairTest true true ps = true

end Config
end Uniform
