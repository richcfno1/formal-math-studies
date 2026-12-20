namespace Pyramid

def valid : Nat → Nat → Nat
| 0, k => if k = 0 then 1 else 0
| n+1,k => if k*2 > n+2 then 0 else
   valid n k ||| if k=0 then 0 else valid n (k-1) <<< (2^n)

def bits (m k : Nat) : Nat :=
 match k with
 | 0 => (1 <<< (2^m)) - 1
 | j+1 => let z := bits m j; z ||| z <<< (2^(m+j+2))

def shift (d i t : Nat) : Nat :=
 (t <<< (2^i)) &&& ((bits i (d-i-2)) <<< (2^(i+1)))

def loop (d : Nat) (t : Nat) (rev : Bool) (k : Nat) : Nat × Nat :=
 match k with
 | 0 => (0,0)
 | j+1 => let (f,z) := loop d t rev j
          let y := shift d (if rev then d-j-2 else j) (t ||| f)
          (y,z ||| y)

def pre (d t : Nat) : Nat := (loop d t true (d-1)).2 ||| (loop d t false (d-1)).2

end Pyramid
