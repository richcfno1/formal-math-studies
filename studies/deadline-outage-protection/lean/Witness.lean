import Intervals
import Mathlib.Data.Finset.Max

/-! An interval witness for every refused removal. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def pastSet (H : Finset ℕ) (t : ℕ) := H.filter fun k => k < t

def tail (I H : Finset ℕ) (t : ℕ) := (I ∩ H).filter fun k => t < k

theorem prefix_next (H : Finset ℕ) (t : ℕ) :
    (pastSet H (t+1)).card = (pastSet H t).card + (if t ∈ H then 1 else 0) := by
  by_cases e : t ∈ H
  · have eq : pastSet H (t+1) = insert t (pastSet H t) := by
      ext k
      by_cases h : k = t
      · subst k
        simp [pastSet,e]
      simp [pastSet,h,show k < t+1 ↔ k < t by omega]
    rw [eq,card_insert_of_notMem (by simp [pastSet]),ite_eq_left e]
  have eq : pastSet H (t+1) = pastSet H t := by
    ext k
    by_cases h : k = t
    · subst k
      simp [pastSet,e]
    simp [pastSet,show k < t+1 ↔ k < t by omega]
  simp [e,eq]

theorem prefix_balance {I : Finset ℕ} (h : Block I) {t : ℕ} (e : t ∈ I)
    {l : ℕ} (hl : l ∈ I) (low : ∀ k ∈ I, l ≤ k) (H : Finset ℕ) :
    (pastSet H (t+1)).card + (tail I H t).card =
      (pastSet H l).card + (I ∩ H).card := by
  have dl : Disjoint (pastSet H (t+1)) (tail I H t) := by
    refine disjoint_left.mpr fun k a c => ?_
    exact (Nat.le_of_lt_succ (mem_filter.mp a).2).not_gt (mem_filter.mp c).2
  have dr : Disjoint (pastSet H l) (I ∩ H) := by
    refine disjoint_left.mpr fun k a c => ?_
    exact (low k (mem_inter.mp c).1).not_gt (mem_filter.mp a).2
  rw [← card_union_of_disjoint dl, ← card_union_of_disjoint dr]
  congr 1
  ext k
  simp only [mem_union,pastSet,tail,mem_filter,mem_inter]
  have lk := low t e
  have z := h l hl t e k
  constructor
  · rintro (⟨hk,hk'⟩|⟨⟨hi,hk⟩,_⟩)
    · by_cases lt : k < l
      · exact Or.inl ⟨hk,lt⟩
      exact Or.inr ⟨z (by omega) (by omega),hk⟩
    exact Or.inr ⟨hi,hk⟩
  rintro (⟨hk,hk'⟩|⟨hi,hk⟩)
  · exact Or.inl ⟨hk,by omega⟩
  by_cases lt : t < k
  · exact Or.inr ⟨⟨hi,hk⟩,lt⟩
  exact Or.inl ⟨hk,by omega⟩

theorem critical (hw : Windows W) (safe : Robust W H b) {t : ℕ}
    (refused : ¬Robust W (H.erase t) b) :
    ∃ I, Block I ∧ t ∈ I ∧ t ∈ H ∧ (I ∩ H).card = (inside W I).card ∧
      I.card < (inside W I).card + b := by
  rw [interval_test hw] at refused
  push Not at refused
  obtain ⟨I,hI,e⟩ := refused
  have need : I.card < (inside W I).card+b := lt_of_not_ge fun z => e (Or.inl z)
  have h := ((interval_test hw).mp safe I hI).resolve_left need.not_ge
  have lt : (I ∩ H.erase t).card < (inside W I).card := lt_of_not_ge fun z => e (Or.inr z)
  have eq : I ∩ H.erase t = (I ∩ H).erase t := by ext; simp; tauto
  rw [eq] at lt
  have ht : t ∈ I ∩ H := by
    by_contra ne
    rw [erase_eq_of_notMem ne] at lt
    omega
  rw [card_erase_of_mem ht] at lt
  exact ⟨I,hI,(mem_inter.mp ht).1,(mem_inter.mp ht).2,by omega,need⟩

theorem exchange (hw : Windows W) (safe : Robust W H b) {t : ℕ}
    (refused : ¬Robust W (H.erase t) b) {Z : Finset ℕ} (alt : Robust W Z b)
    (past : ∀ l ≤ t, (pastSet H l).card ≤ (pastSet Z l).card)
    (future : ∀ k ∈ Z, t < k → k ∈ H) :
    (pastSet H (t+1)).card ≤ (pastSet Z (t+1)).card := by
  obtain ⟨I,hI,e,_,tight,need⟩ := critical hw safe refused
  have h := ((interval_test hw).mp alt I hI).resolve_left need.not_ge
  have le : tail I Z t ⊆ tail I H t := by
    intro k hk
    obtain ⟨a,c⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp a).1,future k (mem_inter.mp a).2 c⟩,c⟩
  let l := I.min' ⟨t,e⟩
  have hl : l ∈ I := min'_mem I _
  have low : ∀ k ∈ I, l ≤ k := fun k hk => min'_le _ _ hk
  have p := past l (low t e)
  have a := prefix_balance hI e hl low H
  have c := prefix_balance hI e hl low Z
  have z := card_le_card le
  omega

end Outage
