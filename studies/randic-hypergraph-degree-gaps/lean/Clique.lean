import Window
import Existence

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e : Edge} {n k r x : ℕ}

def clique (k n : ℕ) := (range n).powersetCard k

theorem size (k n : ℕ) : (clique k n).card = n.choose k := by simp [clique]

theorem competitor (w : Window k n r) :
    ∃ H, Has k (count k n r) H ∧ clique k n ⊆ H := by
  have j : clique k n ⊆ clique k (n+1) := powersetCard_mono (range_mono (by omega))
  obtain ⟨H,a,b,c⟩ := exists_subsuperset_card_eq (n:=count k n r) j
    (by rw [size]; exact w.between.1.le) (by rw [size]; exact w.between.2.le)
  exact ⟨H,⟨c,fun e u => (mem_powersetCard.mp (b u)).2⟩,a⟩

theorem oldDegree (s : clique k n ⊆ E) (hk : 0 < k) (hx : x ∈ range n) :
    D k n ≤ deg E x := by
  have j : D k n = (((range n).erase x).powersetCard (k-1)).card := by
    rw [card_powersetCard,card_erase_of_mem hx,card_range]
    rfl
  rw [j,deg]
  apply card_le_card_of_injOn (insert x)
  · intro f a
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    have p : x ∉ f := fun h => notMem_erase x _ (u h)
    refine mem_filter.mpr ⟨s (mem_powersetCard.mpr ⟨?_,?_⟩),mem_insert_self _ _⟩
    · exact insert_subset hx (u.trans (erase_subset _ _))
    rw [card_insert_of_notMem p,v]
    omega
  intro f a g b d
  have p : x ∉ f := fun h => notMem_erase x _ ((mem_powersetCard.mp a).1 h)
  have q : x ∉ g := fun h => notMem_erase x _ ((mem_powersetCard.mp b).1 h)
  exact (erase_insert p).symm.trans ((congrArg (fun u : Edge => u.erase x) d).trans (erase_insert q))

theorem oldProduct (s : clique k n ⊆ E) (hk : 0 < k) (h : e ∈ clique k n) :
    (D k n)^k ≤ product E e := by
  obtain ⟨u,v⟩ := mem_powersetCard.mp h
  calc
    _ = ∏ _ ∈ e, D k n := by rw [prod_const,v]
    _ ≤ product E e := prod_le_prod (fun x hx => oldDegree s hk (u hx))

theorem lower (s : clique k n ⊆ E) (hk : 0 < k) :
    (n.choose k : ℝ) * Real.sqrt ((D k n : ℝ)^k) ≤ score E := by
  let z := Real.sqrt ((D k n : ℝ)^k)
  calc
    _ = ∑ _ ∈ clique k n, z := by simp [size,z]
    _ ≤ ∑ e ∈ clique k n, phi (product E e) := by
      apply sum_le_sum
      intro e h
      have p : z ≤ Real.sqrt (product E e) :=
        Real.sqrt_le_sqrt (by exact_mod_cast oldProduct s hk h)
      exact p.trans (le_add_of_nonneg_left (by positivity))
    _ ≤ score E := sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by unfold phi; positivity)

end
end Randic
