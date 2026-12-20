import Basis

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem pos (p : Source S a) (h : 1 ≤ n) : 0 < a n := (p n h).1.1

theorem missing (p : Source S a) (h : 1 ≤ n) : ¬Rep S a (n-1) (a n) := (p n h).1.2

theorem smaller (p : Source S a) (h : 1 ≤ n) (e : x < a n) : Rep S a (n-1) x := by
  by_cases t : x=0
  · exact ⟨∅,by simp [Legal,t]⟩
  by_contra u
  exact (Nat.not_le.mpr e) ((p n h).2 (show x ∈ _ from ⟨by omega,u⟩))

theorem raise (r : Rep S a m x) (h : m ≤ n) : Rep S a n x := by
  obtain ⟨L,p,d⟩ := r
  exact ⟨L,restrict p (Subset.refl _) (fun i hi => (p.1 i hi).2.trans h),d⟩

theorem single (S : Finset ℕ) (a : ℕ → ℕ) (h : 1 ≤ i) (e : i ≤ n) : Rep S a n (a i) := by
  exact ⟨{i},by simp [Legal,h,e]⟩

theorem grows (p : Source S a) (h : 1 ≤ m) (e : m<n) : a m < a n := by
  by_contra! u
  rcases lt_or_eq_of_le u with t|t
  · exact missing p (by omega : 1≤n) (raise (smaller p h t) (by omega))
  have q := single S a h (by omega : m≤n-1)
  rw [← t] at q
  exact missing p (by omega) q

theorem mono (p : Source S a) (h : 1 ≤ m) (e : m≤n) : a m ≤ a n := by
  rcases eq_or_lt_of_le e with rfl|q
  · exact le_rfl
  exact (grows p h q).le

theorem add_last (p : Legal S m L) (e : m<n) (d : ∀ i ∈ L, n-i ∉ S) :
    Legal S n (insert n L) := by
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · omega
    have := p.1 _ h
    omega
  intro i hi j hj ij
  rcases mem_insert.mp hj with rfl|g
  · exact d _ (mem_insert.mp hi |>.resolve_left (by omega))
  have := p.1 j g
  exact p.2 i ((mem_insert.mp hi).resolve_left (by omega)) j g ij

theorem extend (r : Rep S a m x) (e : m<n) (d : ∀ i, 1≤i → i≤m → n-i ∉ S) :
    Rep S a n (a n+x) := by
  obtain ⟨L,p,rfl⟩ := r
  refine ⟨insert n L,add_last p e (fun i hi => d i (p.1 _ hi).1 (p.1 _ hi).2),?_⟩
  exact sum_insert (fun h => Nat.not_le.mpr e (p.1 _ h).2)

theorem basic (p : Source S a) (b : ∀ i ∈ S, i≤k) (h : k<n) :
    a n + a (n-k) ≤ a (n+1) := by
  by_contra! e
  have t := grows p (by omega : 1≤n) (by omega : n<n+1)
  have f := smaller p (by omega : 1≤n-k) (show a (n+1)-a n<a (n-k) by omega)
  have g := extend f (by omega : n-k-1<n) (fun i _ hi u => by have := b _ u; omega)
  rw [Nat.add_sub_of_le t.le] at g
  exact missing p (by omega : 1≤n+1) g

end
end Lid
