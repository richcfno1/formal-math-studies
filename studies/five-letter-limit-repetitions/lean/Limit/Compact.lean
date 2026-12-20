import Limit.Cap

/-!
A direct compactness argument over a finite alphabet. The choice at stage d
preserves arbitrarily large circumferences with the first d letters fixed.
No computability of the resulting infinite word is assumed.
-/
namespace LimitWords

abbrev Stream (n : Nat) := Nat → Fin n

def Safe {n : Nat} (w : Stream n) : Prop :=
  ∀ i p, 0 < p → ¬ (∀ j, j < cap (n-1) p + 1 → w (i+j) = w (i+p+j))

private theorem frequent {α : Type} (P : α → Nat → Prop) (l : List α)
    (h : ∀ N, ∃ x ∈ l, ∃ m, N ≤ m ∧ P x m) :
    ∃ x ∈ l, ∀ N, ∃ m, N ≤ m ∧ P x m := by
  induction l with
  | nil =>
    obtain ⟨x,hx,_⟩ := h 0
    simp at hx
  | cons x l ih =>
    by_cases first : ∀ N, ∃ m, N ≤ m ∧ P x m
    · exact ⟨x,by simp,first⟩
    have bad : ∃ N, ¬ ∃ m, N ≤ m ∧ P x m := Classical.not_forall.mp first
    obtain ⟨N,hn⟩ := bad
    have alt : ∀ M, ∃ y ∈ l, ∃ m, M ≤ m ∧ P y m := by
      intro M
      obtain ⟨y,hy,m,le,p⟩ := h (max N M)
      rcases List.mem_cons.mp hy with eq | mem
      · subst y
        exact False.elim (hn ⟨m,by omega,p⟩)
      · exact ⟨y,mem,m,by omega,p⟩
    obtain ⟨y,hy,ok⟩ := ih alt
    exact ⟨y,List.mem_cons_of_mem _ hy,ok⟩

private def Prefix {n : Nat} (d : Nat) (u : Stream n) : Prop :=
  ∀ N, ∃ m, N ≤ m ∧ ∃ w : Stream n, (∀ j, j < d → w j = u j) ∧
    ∀ i p, 0 < p → p < m → ¬ (∀ j, j < cap (n-1) p + 1 → w (i+j) = w (i+p+j))

private theorem extend {n d : Nat} (u : Stream n) (ok : Prefix d u) :
    ∃ v : {v : Stream n // Prefix (d+1) v}, ∀ j, j < d → v.val j = u j := by
  let P := fun (x : Fin n) (m : Nat) => ∃ w : Stream n, w d = x ∧
    (∀ j, j < d → w j = u j) ∧
    ∀ i p, 0 < p → p < m → ¬ (∀ j, j < cap (n-1) p + 1 → w (i+j) = w (i+p+j))
  have h : ∀ N, ∃ x ∈ List.finRange n, ∃ m, N ≤ m ∧ P x m := by
    intro N
    obtain ⟨m,le,w,hp,hw⟩ := ok N
    exact ⟨w d,List.mem_finRange _,m,le,w,rfl,hp,hw⟩
  obtain ⟨x,_,hx⟩ := frequent P _ h
  let v := fun j => if j = d then x else u j
  have next : Prefix (d+1) v := by
    intro N
    obtain ⟨m,le,w,ex,hp,hw⟩ := hx N
    refine ⟨m,le,w,?_,hw⟩
    intro j hj
    unfold v
    split
    · subst j
      exact ex
    · exact hp _ (by omega)
  exact ⟨⟨v,next⟩,fun j hj => ite_eq_right (by omega : j ≠ d)⟩

theorem compact {n : Nat} (h : Circles n) : ∃ w : Stream n, Safe w := by
  obtain ⟨_,_,u,_⟩ := h 1
  have zero : Prefix 0 u := by
    intro N
    obtain ⟨m,le,w,_,ok⟩ := h N
    exact ⟨m,le,w,fun j hj => False.elim (by omega),ok⟩
  let path : (d : Nat) → {v : Stream n // Prefix d v} := Nat.rec
    (motive := fun d => {v : Stream n // Prefix d v}) ⟨u,zero⟩
    (fun _ v => Classical.choose (extend v.val v.property))
  have agree (d j : Nat) (hj : j < d) : (path (d+1)).val j = (path d).val j :=
    Classical.choose_spec (extend _ (path d).property) j hj
  let w := fun j => (path (j+1)).val j
  have stable (d j : Nat) (hj : j < d) : (path d).val j = w j := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases eq : d = j
      · subst d
        rfl
      rw [agree _ _ (by omega),ih (by omega)]
  refine ⟨w,?_⟩
  intro i p hp eq
  let d := i+p+cap (n-1) p+1
  obtain ⟨m,le,v,hv,free⟩ := (path d).property (p+1)
  apply free i p hp (by omega)
  intro j hj
  have hj₀ : i+j < d := by unfold d; omega
  have hj₁ : i+p+j < d := by unfold d; omega
  rw [hv _ hj₀,hv _ hj₁,stable _ _ hj₀,stable _ _ hj₁]
  exact eq j hj

end LimitWords
