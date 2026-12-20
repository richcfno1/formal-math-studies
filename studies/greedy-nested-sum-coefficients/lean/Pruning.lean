import Adjacent

open Finset
namespace Fried

variable {n m i : ℕ} {a : Vec}

def descending (a : Vec) := ∀ j, a (j+1) ≤ a j

/-- First position of a run with a second copy, or a new final singleton. -/
def eligible (n : ℕ) (a : Vec) (i : ℕ) :=
  i ≤ n ∧ (i=0 ∨ a i ≠ a (i-1)) ∧ (i=n ∨ a i=a (i+1))

def pick (n m : ℕ) (a : Vec) (i : ℕ) :=
  eligible n a i ∧
  ∀ j, eligible n a j → C n (m+1) (bump a j) ≤ C n (m+1) (bump a i)

theorem tests (hn : 0 < n) :
    eligible n a i ↔ i ≤ n ∧
    ((i=n ∧ a i ≠ a (i-1)) ∨
    (0<i ∧ i<n ∧ a i ≠ a (i-1) ∧ a i=a (i+1)) ∨
    (i=0 ∧ a i=a (i+1))) := by
  unfold eligible
  omega

theorem sorted_bump (hd : descending a) (he : eligible n a i) : descending (bump a i) := by
  intro j
  have hj := hd j
  rw [bumped,bumped]
  by_cases h : j+1=i
  · subst i
    have hh : a (j+1) ≠ a j := he.2.1.resolve_left (by omega)
    split_ifs <;> omega
  rw [ite_eq_right h]
  omega

theorem pruned_max (ha : feasible n m a) (hd : descending a) :
    ∃ i, eligible n a i ∧ ∀ j, j ≤ n → C n (m+1) (bump a j) ≤ C n (m+1) (bump a i) := by
  let f := fun i => C n (m+1) (bump a i)
  obtain ⟨u,hu,hmax⟩ := exists_max_image (range (n+1)) f ⟨n,mem_range.mpr (by omega)⟩
  let s := (range (n+1)).filter (fun i => f i=f u)
  obtain ⟨i,hi,hl⟩ := exists_max_image s id ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hin,he⟩ := mem_filter.mp hi
  have hil := Nat.le_of_lt_succ (mem_range.mp hin)
  have hg : ∀ j, j ≤ n → f j ≤ f i := fun j hj => he.symm ▸ hmax j (mem_range.mpr (by omega))
  refine ⟨i,⟨hil,?_,?_⟩,hg⟩
  · cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      right
      intro hc
      have hh : a i=a (i+1) := hc.symm
      exact (Nat.not_lt_of_le (hg i (by omega))) (prefer_left ha hil hh)
  · by_cases heq : i=n
    · exact Or.inl heq
    right
    by_contra hc
    have hi' : i < n := by omega
    have h' : a (i+1) < a i := lt_of_le_of_ne (hd i) (Ne.symm hc)
    have hf : f (i+1)=f i := le_antisymm (hg _ hi') (prefer_right ha hi' h')
    have : i+1 ≤ i := hl (i+1) (mem_filter.mpr
      ⟨mem_range.mpr (by omega),hf.trans he⟩)
    omega

theorem can_pick (ha : feasible n m a) (hd : descending a) : ∃ i, pick n m a i := by
  obtain ⟨i,hi,h⟩ := pruned_max ha hd
  exact ⟨i,hi,fun j hj => h j hj.1⟩

theorem picked (ha : feasible n m a) (ho : best n m a)
    (hd : descending a) (hp : pick n m a i) :
    feasible n (m+1) (bump a i) ∧ best n (m+1) (bump a i) ∧ descending (bump a i) := by
  obtain ⟨u,hu,hm⟩ := pruned_max ha hd
  exact ⟨feasible_bump ha hp.1.1,
    greedy ha ho (fun j hj => (hm j hj).trans (hp.2 u hu)), sorted_bump hd hp.1⟩

end Fried
