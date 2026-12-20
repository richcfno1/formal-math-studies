import URT.Small.Core

namespace URT.Small

structure Plane where
  left : Nat
  right : Nat
  front : Nat

/-- Simultaneous shift-register equations for one two-colouring. -/
def Plane.valid (z : Plane) (a x y len : Nat) : Bool :=
  let swap := z.left ^^^ z.right
  let h0 := (z.left >>> 1) ^^^ z.right ^^^ (swap &&& (x ||| y))
  let h1 := (z.right >>> 1) ^^^ z.front ^^^ ((z.front ^^^ z.right) &&& y)
  let vv := (z.front >>> a) ^^^ z.left ^^^ (swap &&& x) ^^^ ((z.left ^^^ z.front) &&& y)
  (h0 ||| h1 ||| vv) &&& low len == 0

def diff (p : Nat) : List Plane → Nat
  | [] => 0
  | z :: rest => (z.front ^^^ (z.front >>> p)) ||| diff p rest

def spread (d k : Nat) : Nat → Nat
  | 0 => d
  | f+1 =>
    if k = 0 then d else
      let b := spread d (k/2) f
      b ||| (b >>> (k-k/2))

/-- Mark possible starts of 1231. -/
def marks (x y n : Nat) :=
  let one := low n ^^^ (x ||| y)
  one &&& (x >>> 1) &&& (y >>> 2) &&& (one >>> 3)

/-- Compare opposite letters from the center outwards. -/
def mirror (ps : List Plane) (g : Nat) (mask : Nat) (q : Nat) : Bool :=
  let d := mask ^^^ (mask &&& (diff g ps >>> q))
  if d = 0 then true else
    match q with
    | 0 => false
    | q+1 => mirror ps (g+2) d q

namespace Config

def kernelCap (c : Config) (p : Nat) :=
  c.g.n * ((p-(c.k-2)*c.spare)/(c.g.n*(c.k-2))+1) + (c.k-2) - 1

def cap (c : Config) (p : Nat) :=
  if p % c.g.n = 0 && c.k-2 < c.spare then
    min (p/(c.k-2)) (c.kernelCap p)
  else p/(c.k-2)

def packet (c : Config) (z a : Bool) :=
  packed c.g.n (fun i => c.g.bits z (c.f.tile a i).1) c.f.n

def super (c : Config) (z a : Bool) :=
  packed (c.g.n*c.f.n) (fun i => c.packet z (c.f.tile a i).1) c.f.n

def plane (c : Config) (z : Bool) :=
  packed c.width (fun i => c.super z (c.seed.testBit i)) c.n

def valid (c : Config) (ps : List Plane) : Bool :=
  let x := c.plane false
  let y := c.plane true
  (x &&& y == 0) &&
  (y &&& ((y >>> 1) ||| (x >>> 2)) == 0) &&
  (spread (marks x y c.len) (c.marker-4) 6 &&& low c.starts == low c.starts) &&
  (ps.all fun z => z.valid (c.k-2) x y c.len)

def forwards (c : Config) (ps : List Plane) : Bool :=
  (List.range c.limit).all fun p =>
    p == 0 || (spread (diff p ps) (c.cap p) 8 &&& low c.starts == low c.starts)

def backwards (c : Config) (ps : List Plane) : Bool :=
  (List.range ((c.k-3)*(c.k+c.marker))).all fun g =>
    mirror ps (g+1) (low c.starts) (g/(c.k-3))

structure Checked (c : Config) (ps : List Plane) : Prop where
  alg : c.Algebra
  valid : c.valid ps = true
  direct : c.forwards ps = true
  reverse : c.backwards ps = true

end Config

end URT.Small
