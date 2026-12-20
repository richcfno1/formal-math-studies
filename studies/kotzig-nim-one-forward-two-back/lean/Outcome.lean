import Residue

namespace Kotzig
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

theorem all_rings (h : 3 ≤ n) : Gamma 1 (n-2) n ↔ residue n := by
  rw [starts ⟨by omega, by omega⟩ ⟨by omega,by omega⟩,
    adjacent_p (by rw [List.length_replicate];omega)]
  have e : List.replicate (n-1) true = ones (n-3+2) := by
    unfold ones; rw [show n-3+2=n-1 by omega]
  rw [e,ring_rule,show n-3+3=n by omega]

theorem reflected (h : 3 ≤ n) : Gamma 1 (n-2) n ↔ Gamma 2 (n-1) n := by
  rw [starts ⟨by omega, by omega⟩ ⟨by omega,by omega⟩,
    starts ⟨by omega, by omega⟩ ⟨by omega,by omega⟩,
    reverse_p (show 1 < n by omega) (show n - 2 < n by omega)
      (by rw [List.length_replicate];omega)]
  rw [show n-(n-2)=2 by omega, List.reverse_replicate]

/-- Tan and Ward, INTEGERS 14 (2014), #G06, Conjecture 4.20. -/
theorem conjecture420 (m : ℕ) (hm : 1 < m) :
    Gamma 1 m (2+m) ↔ m%10 = 1 ∨ m%10 = 5 ∨ m%10 = 6 := by
  have h := all_rings (n := 2+m) (by omega)
  rw [show 2+m-2=m by omega] at h
  rw [h]
  unfold residue
  omega

/-- The same problem under reflection. Counted together with 4.20. -/
theorem conjecture421 (m : ℕ) (hm : 2 < m) :
    Gamma 2 m (1+m) ↔ m%10 = 2 ∨ m%10 = 6 ∨ m%10 = 7 := by
  have h := (reflected (n := 1+m) (by omega)).symm.trans (all_rings (by omega))
  rw [show 1+m-1=m by omega] at h
  rw [h]
  unfold residue
  omega

theorem periods (N d : ℕ) :
    (∀ n, N ≤ n → 3 ≤ n → (Gamma 1 (n-2) n ↔ Gamma 1 (n+d-2) (n+d))) ↔
    d%10 = 0 := by
  constructor
  · intro h
    have f (r : ℕ) (e : 3 ≤ r) :=
      (all_rings (n := 10*N+r) (by omega)).symm.trans
        ((h _ (by omega) (by omega)).trans (all_rings (by omega)))
    have u := f 3 (by decide)
    have v := f 7 (by decide)
    have w := f 8 (by decide)
    unfold residue at *
    omega
  · intro h n _ z
    rw [all_rings z,all_rings (by omega)]
    unfold residue
    omega

/-- Winning first destination with the origin already labelled. -/
def Wins (n j : ℕ) : Prop :=
  let U := (range n).erase 0
  Legal n 1 (n-2) 0 U j ∧ Lost n 1 (n-2) j (U.erase j)

theorem wins_shift (hn : 3 ≤ n) (ha : d = 1 ∨ d = n-2)
    (h : Shift d (List.replicate (n-1) true) v) : Wins n d ↔ P v := by
  have g := view_start (n := n) (by omega)
  have next := g.after h
  have u := g.move h
  have e : (0+d)%n = d := by rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  rw [e] at next u
  unfold Wins
  dsimp
  have l : Legal n 1 (n-2) 0 ((range n).erase 0) d := by
    refine ⟨u,?_⟩
    rcases ha with rfl | rfl
    · exact .inl e.symm
    · exact .inr e.symm
  rw [and_iff_right l,equivalent ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ next,
    adjacent_p (by rw [h.len,List.length_replicate];omega)]

theorem first_clockwise (hn : 3 ≤ n) :
    Wins n 1 ↔ n%10 = 2 ∨ n%10 = 6 := by
  let k := n-3
  have l : n = k+3 := by unfold k; omega
  have e : List.replicate (n-1) true = true :: ones (k+1) := by
    rw [show n-1=k+1+1 by omega]
    exact ones_start _
  have h : Shift 1 (List.replicate (n-1) true) (ones (k+1) ++ [false]) := by
    rw [e,one_iff];simp
  rw [wins_shift hn (.inl rfl) h,forward_rule]
  omega

theorem first_back (hn : 3 ≤ n) :
    Wins n (n-2) ↔ n%5 = 4 ∨ n%5 = 0 ∨ n%5 = 1 := by
  let k := n-3
  have l : n = k+3 := by unfold k; omega
  have e : List.replicate (n-1) true = ones k ++ [true,true] := by
    rw [show n-1=k+2 by omega]
    exact List.replicate_add k 2 true
  have h : Shift (n-2) (List.replicate (n-1) true) (tail 1 ++ ones k) := by
    exact ⟨ones k,[true], by simp only [ones,List.length_replicate]; omega,e,rfl⟩
  rw [wins_shift hn (.inr rfl) h, pure_rule (t := 0)]
  simp [pureMark]
  omega

end
end Kotzig
