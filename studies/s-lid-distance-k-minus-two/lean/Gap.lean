import Growth

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}
variable {c : ℕ}

def band (k c : ℕ) := (Icc 1 k).erase (k-c)

theorem band_mem : i ∈ band k c ↔ i ≠ k-c ∧ 1≤i ∧ i≤k := by
  simp only [band,mem_erase,mem_Icc]

theorem base_gain (p : Source (band k c) a) (h : k<n) :
    a n + a (n-k) ≤ a (n+1) := basic p (fun _ e => (band_mem.mp e).2.2) h

theorem gap (h : Legal (band k c) m L) (u : i ∈ L) (v : j ∈ L) (e : i<j) :
    j-i=k-c ∨ k<j-i := by
  have := h.2 i u j v e
  rw [band_mem] at this
  omega

theorem down (h : Legal S n L) (b : n ∉ L) : Legal S (n-1) L := by
  refine restrict h (Subset.refl _) ?_
  intro i hi
  have := h.1 i hi
  have : i≠n := by rintro rfl; contradiction
  omega

theorem empty_sum (h : Legal S 0 L) (a : ℕ → ℕ) : ∑ j ∈ L,a j = 0 := by
  have e : L = ∅ := eq_empty_of_forall_notMem fun i hi => by have := h.1 i hi; omega
  rw [e,sum_empty]

theorem drop (h : Legal (band k c) m L) (e : m ∈ L) :
    Legal (band k c) (m-(k-c)) (L.erase m) := by
  apply restrict h (erase_subset _ _)
  intro i hi
  obtain ⟨ne,b⟩ := mem_erase.mp hi
  have := h.1 _ b
  have := gap h b e (by omega)
  omega

theorem peel (p : Source (band k c) a) (h : Legal (band k c) m L) :
    ∃ T, Legal (band k c) (m-(k-c)) T ∧ ∑ j ∈ L,a j ≤ a m + ∑ j ∈ T,a j := by
  rcases L.eq_empty_or_nonempty with rfl|b
  · exact ⟨∅,by simp [Legal]⟩
  let t := L.max' b
  have e : t ∈ L := max'_mem _ _
  have u := h.1 t e
  refine ⟨L.erase t,restrict h (erase_subset _ _) ?_,?_⟩
  · intro i hi
    obtain ⟨ne,f⟩ := mem_erase.mp hi
    have q : i≤t := le_max' _ _ f
    have := gap h f e (by omega)
    omega
  rw [← sum_erase_add _ _ e,add_comm]
  exact Nat.add_le_add_right (mono p u.1 u.2) _

theorem short (p : Source (band k c) a) (h : Legal (band k c) m L) (b : m ≤ k-c) :
    ∑ j ∈ L, a j ≤ a m := by
  obtain ⟨T,t,e⟩ := peel p h
  rw [Nat.sub_eq_zero_of_le b] at t
  rw [empty_sum t,add_zero] at e
  exact e

end
end Lid
