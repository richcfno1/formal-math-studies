import Products.Data

namespace Products.Data
open Finite

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

def smallTab : Nat → Table
  | 1 => ⟨1, 0x0⟩
  | 2 => ⟨1, 0x0⟩
  | 3 => ⟨28, 0x4009522⟩
  | 4 => ⟨1, 0x0⟩
  | 5 => ⟨28, 0x72d3902⟩
  | 6 => ⟨28, 0xb483344⟩
  | 7 => ⟨126, 0x889108c08608502c0d0280204050110⟩
  | _ => ⟨1,0⟩

def smallTest (p : Nat) := passes 8 8 p ((p-1)/2) small (smallTab p)

private theorem h1 : smallTest 1 = true := by decide +kernel
private theorem h2 : smallTest 2 = true := by decide +kernel
private theorem h3 : smallTest 3 = true := by decide +kernel
private theorem h4 : smallTest 4 = true := by decide +kernel
private theorem h5 : smallTest 5 = true := by decide +kernel
private theorem h6 : smallTest 6 = true := by decide +kernel
private theorem h7 : smallTest 7 = true := by decide +kernel

theorem smallValid (p : Nat) (h0 : 0 < p) (hm : p ≤ 7) : smallTest p = true := by
  by_cases e : p = 1
  · subst p; exact h1
  by_cases e : p = 2
  · subst p; exact h2
  by_cases e : p = 3
  · subst p; exact h3
  by_cases e : p = 4
  · subst p; exact h4
  by_cases e : p = 5
  · subst p; exact h5
  by_cases e : p = 6
  · subst p; exact h6
  by_cases e : p = 7
  · subst p; exact h7
  omega

end Products.Data
