import Guards

namespace Guards

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k n m : ℕ}

def Separated (G : SimpleGraph V) (k : ℕ) (p : Post V n) :=
  ∀ i j, i ≠ j → 2*k < G.dist (p i) (p j)

theorem disjoint (h : G.Connected) {p : Post V n} (s : Separated G k p)
    {i j : Fin n} {x : V} (a : G.dist (p i) x ≤ k) (b : G.dist (p j) x ≤ k) : i=j := by
  by_contra ne
  have t := triangle h (p i) x (p j)
  rw [dist_comm (u:=x)] at t
  have := s i j ne
  omega

theorem matching (h : G.Connected) {p : Post V n} {q : Post V m}
    (s : Separated G k p) (c : Covers G k q) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, G.dist (p i) (q (f i)) ≤ k := by
  choose f d using fun i => c (p i)
  have t (i : Fin n) : G.dist (p i) (q (f i)) ≤ k := by rw [dist_comm]; exact d i
  refine ⟨f,?_,t⟩
  intro i j he
  exact disjoint h s (t i) (by rw [he]; exact t j)

theorem pack_le (h : G.Connected) {p : Post V n} (s : Separated G k p)
    (c : Static G k m) : n ≤ m := by
  obtain ⟨q,hq⟩ := c
  obtain ⟨f,d,_⟩ := matching h s hq
  simpa using Fintype.card_le_of_injective f d

theorem packing_bound [Fintype V] (h : G.Connected) {p : Post V n} (s : Separated G k p) :
    n ≤ gamma G k := pack_le h s (gamma_spec _ _)

theorem aligned (h : G.Connected) {p q : Post V n} (s : Separated G k p)
    (c : Covers G k q) : ∃ f : Equiv.Perm (Fin n), ∀ i, G.dist (p i) (q (f i)) ≤ k := by
  obtain ⟨f,d,a⟩ := matching h s c
  exact ⟨Equiv.ofBijective f ⟨d,Finite.injective_iff_surjective.mp d⟩,a⟩

theorem center (h : G.IsTree) (a b : V) (k : ℕ) :
    ∃ z, ∀ y, G.dist a y ≤ G.dist a b → G.dist b y ≤ 2*k → G.dist z y ≤ k := by
  by_cases e : G.dist b a ≤ k
  · refine ⟨a,fun y d _ => ?_⟩
    rw [dist_comm] at e
    omega
  obtain ⟨z,u,v⟩ := cut h.connected k (le_of_not_ge e)
  refine ⟨z,fun y d t => ?_⟩
  have f := four h z y b a
  rw [dist_comm (u:=z) (v:=b),dist_comm (u:=y) (v:=a),dist_comm (u:=y) (v:=b)] at f
  rw [dist_comm (u:=a) (v:=b)] at d
  omega

theorem greedy (h : G.IsTree) (a : V) (k : ℕ) (S : Finset V) :
    ∃ (m : ℕ) (p q : Post V m), (∀ i, p i ∈ S) ∧ Separated G k p ∧
      ∀ y ∈ S, ∃ i, G.dist (q i) y ≤ k := by
  by_cases e : S.Nonempty
  · obtain ⟨x,b,r⟩ := S.exists_max_image (G.dist a) e
    obtain ⟨z,f⟩ := center h a x k
    let T := S.filter (fun y => 2*k < G.dist x y)
    have lt : T.card < S.card := Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun u => by simpa [T] using u b⟩
    obtain ⟨m,p,q,d,s,c⟩ := greedy h a k T
    let P : Post V (m+1) := Fin.cons x p
    let Q : Post V (m+1) := Fin.cons z q
    refine ⟨m+1,P,Q,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact b
      | succ i => simpa [P] using (Finset.mem_filter.mp (d i)).1
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · simpa [P] using (Finset.mem_filter.mp (d _)).2
      · rw [dist_comm]
        simpa [P] using (Finset.mem_filter.mp (d _)).2
      · simpa [P] using s _ _ (fun e => ne (congrArg Fin.succ e))
    · intro y u
      by_cases w : G.dist x y ≤ 2*k
      · exact ⟨0,f y (r y u) w⟩
      obtain ⟨i,t⟩ := c y (Finset.mem_filter.mpr ⟨u,lt_of_not_ge w⟩)
      exact ⟨i.succ,by simpa [Q] using t⟩
  · exact ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun y u => (e ⟨y,u⟩).elim⟩
termination_by S.card

theorem maximum [Fintype V] (h : G.IsTree) (k : ℕ) :
    ∃ p : Post V (gamma G k), Separated G k p := by
  obtain ⟨a⟩ := h.connected.nonempty
  obtain ⟨n,p,q,_,s,c⟩ := greedy h a k Finset.univ
  have d := gamma_le (G:=G) (k:=k) (n:=n) ⟨q,fun y => c y (Finset.mem_univ y)⟩
  have e := le_antisymm (packing_bound h.connected s) d
  subst n
  exact ⟨p,s⟩

end Guards
