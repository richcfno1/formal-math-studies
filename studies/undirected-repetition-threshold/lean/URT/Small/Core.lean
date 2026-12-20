import URT.Basic

namespace URT.Small

abbrev State := Nat → Nat
abbrev States := Nat → State
abbrev Bits := Nat → Bool
abbrev Sym := Bool × Bool
abbrev Ternary := Nat → Sym

def low (n : Nat) := (1 <<< n : Nat) - 1

def packed (q : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => packed q f n ||| ((f n &&& low q) <<< (q*n))

def two (x y : Bool) : Bits := fun i => if i=0 then x else y
def three (x y z : Bool) : Bits := fun i => if i=0 then x else if i=1 then y else z
def both := [false,true]

/-- A uniform binary-input substitution, stored in two binary planes.
A tag lookup certifies recognizability on windows of one block length. -/
structure Rule where
  n : Nat
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  modulus : Nat
  index : Nat

namespace Rule

def bits (c : Rule) (upper a : Bool) : Nat :=
  if upper then (if a then c.y1 else c.y0) else (if a then c.x1 else c.x0)

def tile (c : Rule) (a : Bool) : Ternary := fun i =>
  ((c.bits false a).testBit i,(c.bits true a).testBit i)

def apply (c : Rule) (v : Bits) : Ternary := fun i =>
  c.tile (v (i/c.n)) (i%c.n)

def bin (c : Rule) (v : Bits) : Bits := fun i => (c.apply v i).1

def half (c : Rule) (z : Bool) (x y : Bool) (i : Nat) :=
  (packed c.n (fun j => c.bits z (two x y j)) 2 >>> i) &&& low c.n

def tag (c : Rule) (x y : Bool) (i : Nat) :=
  c.half false x y i ||| (c.half true x y i <<< c.n)

def slot (c : Rule) (v : Nat) := (c.index >>> (5*(v % c.modulus))) % 32

def syncTest (c : Rule) : Bool :=
  both.all fun x => both.all fun y =>
    (List.range c.n).all fun i => c.slot (c.tag x y i) == i

structure Allowed (c : Rule) : Prop where
  width : 2 ≤ c.n
  last : c.tile false (c.n-1) ≠ c.tile true (c.n-1)
  sync : c.syncTest = true

end Rule

/-- Ternary digits 1, 2, 3 select zero-based slots 0, 1, 2. -/
def rank (t : Sym) : Nat := if t.1 then 1 else if t.2 then 2 else 0

def tau (k : Nat) (t : Sym) (x : Nat) : Nat :=
  if x < rank t then x else if x+1 < k then x+1 else rank t

def run (k : Nat) (t : Ternary) : States
  | 0 => id
  | i+1 => fun x => run k t i (tau k (t i) x)

def read (s : States) (i : Nat) := s i 2

structure Perm (k : Nat) (s : State) : Prop where
  bound : ∀ x, x < k → s x < k
  inj : ∀ x y, x < k → y < k → s x = s y → x = y
  onto : ∀ y, y < k → ∃ x, x < k ∧ s x = y

structure Config where
  k : Nat
  f : Rule
  g : Rule
  labels : Nat
  seed : Nat
  n : Nat
  cells : Nat
  allPairs : Bool
  marker : Nat
  spare : Nat

namespace Config

def ren (c : Config) (x : Nat) := (c.labels >>> (5*x)) % 32

def act (c : Config) (x : Bool) := run c.k (c.g.tile x) c.g.n

def child (c : Config) (x : Bool) :=
  run c.k (c.g.apply (fun i => (c.f.tile x i).1)) (c.g.n*c.f.n)

def height (c : Config) := c.k + c.g.n*c.f.n
def limit (c : Config) := (c.k-2)*c.height
def width (c : Config) := c.g.n*c.f.n*c.f.n
def starts (c : Config) := c.width*(c.n-c.cells+1)
def len (c : Config) := c.width*c.n

def allowed (c : Config) (x y : Bool) : Bool := c.allPairs || !x || !y

def cleanTest (c : Config) : Bool :=
  both.all fun x => both.all fun y => !(c.allowed x y) ||
    (List.range c.f.n).all fun i =>
      c.allowed (c.f.bin (two x y) i) (c.f.bin (two x y) (i+1))

def fits (c : Config) (x y z : Bool) (j : Nat) : Bool :=
  decide (j+c.cells ≤ c.n) && (List.range c.cells).all fun a =>
    c.seed.testBit (j+a) == three x y z a

def coverTest (c : Config) : Bool :=
  both.all fun x => both.all fun y => both.all fun z =>
    !(c.allowed x y && c.allowed y z) || (List.range c.n).any (c.fits x y z)

structure Algebra (c : Config) : Prop where
  size : 4 ≤ c.k
  fOK : c.f.Allowed
  gOK : c.g.Allowed
  first : (c.f.tile false 0).1 = false
  twice : ∃ j : Fin (c.f.n-1), (c.f.tile false j.val).1 = false ∧
    (c.f.tile false (j.val+1)).1 = false
  twoLetters : c.f.y0=0 ∧ c.f.y1=0
  start : (c.g.tile false (c.g.n-1)).2 = false
  permBound : ∀ x : Fin c.k, c.ren x.val < c.k
  permInj : ∀ x y : Fin c.k, c.ren x.val=c.ren y.val → x.val=y.val
  permOnto : ∀ y : Fin c.k, ∃ x : Fin c.k, c.ren x.val=y.val
  cross : ∀ b : Bool, ∀ x : Fin c.k,
    c.act b (c.ren x.val) = c.ren (c.child b x.val)
  cellBounds : 2 ≤ c.cells ∧ c.cells ≤ 3 ∧ c.cells ≤ c.n
  room : c.width + (c.limit+c.height) ≤ c.width * c.cells
  markerBounds : 4 ≤ c.marker ∧ c.marker ≤ c.g.n*c.f.n
  spareBounds : c.g.n ≤ c.spare ∧ c.spare ≤ c.k ∧
    c.k + c.g.n*c.f.n ≤ c.f.n*c.spare+1
  clean : c.cleanTest = true
  cover : c.coverTest = true

end Config

end URT.Small
