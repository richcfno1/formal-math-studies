import Gap

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}
variable {c : ℕ}

theorem forbid_top (p : Source (band k c) a) (hc : 0<c) (hk : c<k) (hn : k<n)
    (h : Legal (band k c) n L) (e : ∑ j ∈ L,a j = a n + a (n-k)) : n ∉ L := by
  intro u
  have b := sum_erase_add L a u
  have f : ∑ j ∈ L.erase n,a j = a (n-k) := by omega
  apply missing p (by omega : 1 ≤ n-k)
  refine ⟨L.erase n, restrict h (erase_subset _ _) ?_, f⟩
  intro i hi
  have z := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) hi
  obtain ⟨ne,g⟩ := mem_erase.mp hi
  have := h.1 _ g
  have q := gap h g u (by omega)
  by_contra! d
  have := grows p (by omega : 1≤n-k) (by omega : n-k<i)
  omega

theorem reduce_goal (p : Source (band k c) a) (hc : 0<c) (hk : c<k) (hn : k<n)
    (f : ∀ T, Legal (band k c) (n-1) T → (∑ j ∈ T,a j) ≠ a n+a (n-k)) :
    a (n+1) = a n + a (n-k) := by
  refine Nat.le_antisymm ?_ (base_gain p hn)
  by_contra! g
  obtain ⟨T,h,e⟩ := smaller p (Nat.succ_pos n) g
  change Legal (band k c) n T at h
  exact f T (down h (forbid_top p hc hk hn h e)) e

theorem boundary (p : Source (band k 1) a) (hk : 2≤k) :
    a (k+1+1) = a (k+1) + a (k+1-k) := by
  refine reduce_goal p (by decide) (by omega) (by omega) ?_
  intro T h
  change Legal (band k 1) k T at h
  obtain ⟨V,g,e⟩ := peel p h
  have q := short p g (by omega)
  rw [show k-(k-1)=k+1-k by omega] at q
  have := grows p (by omega : 1≤k) (by omega : k<k+1)
  omega

end
end Lid
