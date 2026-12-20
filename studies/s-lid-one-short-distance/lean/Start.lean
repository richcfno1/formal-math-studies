import Recurrence

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem start (p : Source S a) : a 1 = 1 := by
  have t := pos p (by decide : 1≤1)
  by_contra! f
  obtain ⟨L,h,e⟩ := smaller p (by decide : 1≤1) (by omega : 1<a 1)
  rw [empty_sum h] at e
  omega

theorem index_le (p : Source S a) (h : 1≤n) : n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact pos p h
    have := ih (by omega)
    have := grows p (by omega : 1≤n) (show n<n+1 by omega)
    omega

theorem initial (p : Source (band k 1) a) (h : 1≤n) (t : n≤k) : a n=n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : n=0
    · subst n
      exact start p
    have z := index_le p h
    have q := ih (by omega) (by omega)
    by_contra! u
    obtain ⟨L,w,e⟩ := smaller p h (by omega : n+1<a (n+1))
    have := short p w (by omega)
    change (∑ j ∈ L,a j) ≤ a n at this
    omega

theorem jump (p : Source (band k 1) a) (hk : 2≤k) : a (k+1)=k+2 := by
  have s := initial p (by omega : 1≤k) le_rfl
  have h := grows p (by omega : 1≤k) (show k<k+1 by omega)
  have t : a (k+1) ≠ k+1 := by
    intro e
    have f := extend (single (band k 1) a (by decide : 1≤1) (le_refl 1))
      (by omega : 1<k) (by intro i u v;rw [band_mem];omega)
    rw [start p,s,← e] at f
    exact missing p (Nat.succ_pos k) f
  by_contra! e
  obtain ⟨L,w,z⟩ := smaller p (Nat.succ_pos k) (by omega : k+2<a (k+1))
  obtain ⟨T,v,r⟩ := peel p w
  change (∑ j ∈ L,a j) ≤ a k+∑ j ∈ T,a j at r
  have q := short p v (by omega)
  rw [show k+1-1-(k-1)=1 by omega,start p] at q
  omega

def room (k j : ℕ) : ℕ := if j=k then 1 else j-(k+1)

theorem room_lt (hk : 2≤k) (h : 1≤n) : room k n<n := by
  unfold room
  split <;> omega

theorem all_steps (p : Source (band k 1) a) (hk : 2≤k) (h : 1≤n) :
    a (n+1) = a n + a (room k n+1) := by
  rcases lt_trichotomy n k with t|rfl|t
  · rw [initial p (by omega) (by omega),initial p h t.le,
      show room k n=0 by unfold room;split <;> omega,start p]
  · rw [jump p hk,initial p h le_rfl,show room n n=1 by simp [room],
      initial p (by decide : 1≤1+1) hk]
  rw [recurrence p hk t,show room k n+1=n-k by unfold room;split <;> omega]

end
end Lid
