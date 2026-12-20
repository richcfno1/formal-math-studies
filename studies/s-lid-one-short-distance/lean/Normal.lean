import Start

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def Normal (k m : ℕ) (L : Finset ℕ) : Prop :=
  (∀ i ∈ L, 1≤i ∧ i≤m) ∧ ∀ i ∈ L, ∀ j ∈ L, i<j → i≤room k j

theorem legal (h : Normal k m L) : Legal (band k 1) m L := by
  refine ⟨h.1,?_⟩
  intro i u j v t
  have q := h.2 i u j v t
  have := h.1 i u
  rw [band_mem]
  unfold room at q
  split at q <;> omega

theorem shrink (p : Normal k m L) {T : Finset ℕ} (h : T ⊆ L) (b : ∀ j ∈ T, j ≤ n) :
    Normal k n T :=
  ⟨fun _ hi => ⟨(p.1 _ (h hi)).1,b _ hi⟩, fun _ hi _ hj => p.2 _ (h hi) _ (h hj)⟩

theorem put (hk : 2≤k) (h : Normal k (room k (n+1)) L) :
    Normal k (n+1) (insert (n+1) L) := by
  have := room_lt hk (show 1≤n+1 by omega)
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|u
    · omega
    have := h.1 i u
    omega
  intro i hi j hj e
  rcases mem_insert.mp hj with rfl|u
  · exact (h.1 i ((mem_insert.mp hi).resolve_left (by omega))).2
  have := h.1 j u
  exact h.2 i ((mem_insert.mp hi).resolve_left (by omega)) j u e

def select (a : ℕ → ℕ) : ℕ → ℕ → Finset ℕ
  | 0,_ => ∅
  | m+1,x => if a (m+1) ≤ x then insert (m+1) (select a m (x-a (m+1))) else select a m x

theorem stable (p : Source S a) (h : n≤m) (t : x<a (n+1)) :
    select a m x = select a n x := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    have b := mono p (show 1≤n+1 by omega) (by omega : n+1≤m+1)
    rw [select,ite_eq_right (by omega),ih (by omega)]

theorem greedy (p : Source (band k 1) a) (hk : 2≤k) (h : x<a (m+1)) :
    Normal k m (select a m x) ∧ ∑ i ∈ select a m x, a i = x := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      rw [start p] at h
      simp [select,Normal,show x=0 by omega]
    | succ m =>
      rw [select]
      split
      next u =>
        have t := room_lt hk (show 1≤m+1 by omega)
        rw [all_steps p hk (show 1≤m+1 by omega)] at h
        have w : x-a (m+1)<a (room k (m+1)+1) := by omega
        rw [stable p (by omega : room k (m+1)≤m) w]
        obtain ⟨b,e⟩ := ih _ t w
        have f : m+1 ∉ select a (room k (m+1)) (x-a (m+1)) := by
          intro v
          have := b.1 _ v
          omega
        rw [sum_insert f,e,Nat.add_sub_of_le u]
        exact ⟨put hk b,rfl⟩
      next u =>
        obtain ⟨b,e⟩ := ih m (by omega) (show x<a (m+1) by omega)
        exact ⟨shrink b (Subset.refl _) (fun _ hi => Nat.le_succ_of_le (b.1 _ hi).2),e⟩

theorem recover (p : Source (band k 1) a) (hk : 2≤k) (h : Normal k m L) :
    (∑ i ∈ L,a i)<a (m+1) ∧ select a m (∑ i ∈ L,a i) = L := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    cases m with
    | zero =>
      have z : L=∅ := eq_empty_of_forall_notMem fun i hi => by have := h.1 _ hi;omega
      simp [z,select,start p]
    | succ m =>
      by_cases b : m+1 ∈ L
      · have t := room_lt hk (show 1≤m+1 by omega)
        have q : Normal k (room k (m+1)) (L.erase (m+1)) := by
          apply shrink h (erase_subset _ _)
          intro i hi
          obtain ⟨v,g⟩ := mem_erase.mp hi
          have := h.1 _ g
          exact h.2 i g _ b (by omega)
        obtain ⟨w,e⟩ := ih _ t q
        have f := sum_erase_add L a b
        refine ⟨by rw [all_steps p hk (show 1≤m+1 by omega)];omega,?_⟩
        rw [select,ite_eq_left (by omega),← f,Nat.add_sub_cancel,stable p (by omega : room k (m+1)≤m) w,e,insert_erase b]
      have q : Normal k m L := by
        apply shrink h (Subset.refl _)
        intro i hi
        have := h.1 _ hi
        have : i≠m+1 := by rintro rfl; contradiction
        omega
      obtain ⟨w,e⟩ := ih m (by omega) q
      refine ⟨w.trans (grows p (by omega) (by omega)),?_⟩
      rw [select,ite_eq_right (by omega),e]

theorem spectrum (p : Source (band k 1) a) (hk : 2≤k) :
    x<a (m+1) ↔ ∃! L, Normal k m L ∧ ∑ i ∈ L,a i=x := by
  constructor
  · intro h
    refine ⟨_,greedy p hk h,?_⟩
    rintro L ⟨b,rfl⟩
    exact (recover p hk b).2.symm
  rintro ⟨L,⟨b,rfl⟩,_⟩
  exact (recover p hk b).1

end
end Lid
