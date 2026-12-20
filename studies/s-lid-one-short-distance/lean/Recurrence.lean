import Last
import Envelope

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem forced (p : Source (band k 1) a) (hk : 2≤k) (hn : k+2≤n)
    (r : a n = a (n-1) + a (n-k-1)) (h : Legal (band k 1) (n-1) L)
    (e : ∑ j ∈ L,a j = a n + a (n-k)) :
    n-1 ∈ L ∧ n-k ∈ L := by
  have u : n-1 ∈ L := by
    by_contra w
    have q := down h w
    rw [show n-1-1=n-2 by omega] at q
    have := early p hk hn q
    omega
  refine ⟨u,?_⟩
  have b := drop h u
  rw [show n-1-(k-1)=n-k by omega] at b
  by_contra w
  have v := down b (fun g => w (mem_of_mem_erase g))
  have f := two_term p hk v
  rw [show n-k-1+1=n-k by omega] at f
  have := sum_erase_add L a u
  omega

theorem propagate (p : Source (band k 1) a) (hk : 2≤k) (hn : k+2≤n)
    (r : a n = a (n-1) + a (n-k-1)) :
    a (n+1) = a n + a (n-k) := by
  apply reduce_goal p (by decide) (by omega) (by omega)
  intro L h e
  obtain ⟨u,v⟩ := forced p hk hn r h e
  have v' : n-k ∈ L.erase (n-1) := mem_erase.mpr ⟨by omega,v⟩
  have b := drop h u
  rw [show n-1-(k-1)=n-k by omega] at b
  have w := down (restrict b (erase_subset (n-k) _) (n:=n-k)
    (fun _ hi => (b.1 _ (mem_of_mem_erase hi)).2)) (notMem_erase _ _)
  have z : n-k-1 ∉ (L.erase (n-1)).erase (n-k) := by
    intro hi
    have t := gap h (mem_of_mem_erase (mem_of_mem_erase hi)) u (by omega)
    omega
  have q := sum_erase_add L a u
  have t := sum_erase_add _ a v'
  exact missing p (by omega : 1 ≤ n-k-1)
    ⟨_,down w z,by omega⟩

theorem recurrence (p : Source (band k 1) a) (hk : 2≤k) (hn : k<n) :
    a (n+1) = a n + a (n-k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=k
    · subst n
      exact boundary p hk
    apply propagate p hk (by omega)
    rw [Nat.add_sub_cancel,show n+1-k-1=n-k by omega,ih (by omega)]

end
end Lid
