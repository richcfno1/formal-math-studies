import Std

namespace Four

/-- For a period p, the least number of matching letters that makes a 7/5-power. -/
def excess (p : Nat) := (2*p+4)/5

/-- Compare the two blocks ending at positions n and n-p in a base-four integer. -/
def hit (n w p : Nat) : Bool :=
  decide (p + excess p ≤ n) &&
    (w % 4^(excess p) == (w / 4^p) % 4^(excess p))

/-- These periods suffice to exhaust the search. -/
def stops (n w : Nat) : Bool :=
  [1,2,3,4,8,9,10,21,30,34,81].any (hit n w)

def tree : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | d+1, n, w => [0,1,2,3].all fun x =>
    stops (n+1) (4*w+x) || tree d (n+1) (4*w+x)

/- The leading letters are normalized to 012 (the integer 6). -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem counted : tree 119 3 6 = true := by decide +kernel

end Four
