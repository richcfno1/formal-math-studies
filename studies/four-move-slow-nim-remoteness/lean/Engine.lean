namespace Slow

def radix : List Nat → Nat
  | [] => 1
  | b::bs => (b+1)*radix bs

def width (bs : List Nat) := 5*radix bs

def fill (n : Nat) := (1 <<< n) - 1

def tile (base period : Nat) : Nat → Nat
  | 0 => base
  | i+1 =>
    let x := tile base period i
    x ||| (x <<< (period*2^i))

def mask (step b copies : Nat) : Nat :=
  let p := step*(b+1)
  (tile (fill (step*b) <<< step) p (Nat.log2 copies + 1)) &&& fill (p*copies)

def stepPre (step b copies t : Nat) := (t <<< step) &&& mask step b copies

def sweep (t : Nat) : List Nat → Nat → Nat → Nat
  | [], s, k => t <<< (s*k)
  | _::_, _, 0 => t
  | b::bs, s, k+1 =>
    let d := s*(b+1)
    sweep t bs d (k+1) ||| stepPre s b (width bs) (sweep t bs d k)

def iteration (bs : List Nat) : Nat → Nat
  | 0 => fill (width bs)
  | d+1 => (fill (width bs)) ^^^ ((sweep (iteration bs d) bs 1 4) &&& fill (width bs))

def box := [17,17,10,9,8,6,5]
def check (bs : List Nat) := (iteration bs 19 ^^^ iteration bs 17) = 1 <<< (width bs - 1)
end Slow
