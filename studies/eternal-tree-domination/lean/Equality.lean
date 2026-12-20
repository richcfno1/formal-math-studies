import Transfer

namespace Guards

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

theorem complete (h : G.Connected) {p : Post V n} (s : Separated G k p)
    (pairs : Pairs G k n) : Covers G k p := by
  intro x
  obtain ⟨u,_,a,_,_,⟨j,rfl⟩,_⟩ := pairs x x
  obtain ⟨f,b⟩ := aligned h s a
  exact ⟨f.symm j,by simpa using b (f.symm j)⟩

theorem patrol {p : Post V n} (c : Covers G k p) (d : Short G k p) : Strategy G k n := by
  let S (q : Post V n) := ∀ i, G.dist (p i) (q i) ≤ k
  refine ⟨S,⟨p,fun _ => by simp⟩,?_⟩
  intro q b x
  obtain ⟨i,t⟩ := c x
  let r (j) := if j=i then x else q j
  have a : S r := by
    intro j
    by_cases e : j=i
    · simpa [r,e] using t
    · simpa [r,e] using b j
  exact ⟨r,a,fun j => d j _ _ (b j) (a j),i,by simp [r]⟩

def Partition (G : SimpleGraph V) (k : ℕ) (p : Post V n) :=
  Covers G k p ∧ Short G k p

theorem pair_iff (h : G.IsTree) {p : Post V n} (s : Separated G k p) :
    Pairs G k n ↔ Partition G k p := by
  refine ⟨fun b => ⟨complete h.connected s b,short h s b⟩,
    fun d => pairs_of_strategy (patrol d.1 d.2)⟩

theorem pair_strategy (h : G.IsTree) {p : Post V n} (s : Separated G k p) :
    Pairs G k n ↔ Strategy G k n := by
  exact ⟨fun b => let z := (pair_iff h s).mp b; patrol z.1 z.2,pairs_of_strategy⟩

variable [Fintype V]

theorem classification (h : G.IsTree) {p : Post V (gamma G k)} (s : Separated G k p) :
    gamma G k=online G k ↔ Partition G k p := by
  constructor
  · intro e
    have b : Strategy G k (gamma G k) := e.symm ▸ online_spec G k
    exact (pair_iff h s).mp (pairs_of_strategy b)
  · intro d
    exact le_antisymm (gamma_le_online _ _) (online_le (patrol d.1 d.2))

theorem arbitrary (h : G.IsTree) {p : Post V n} (s : Separated G k p)
    (d : Partition G k p) : gamma G k=n ∧ online G k=n := by
  have a := packing_bound h.connected s
  have b := online_le (patrol d.1 d.2)
  have c := gamma_le_online G k
  omega

theorem partition_iff (h : G.IsTree) (k : ℕ) :
    gamma G k=online G k ↔
    ∃ (n : ℕ) (p : Post V n), Separated G k p ∧ Partition G k p := by
  obtain ⟨q,b⟩ := maximum h k
  refine ⟨fun e => ⟨_,q,b,(classification h b).mp e⟩,?_⟩
  rintro ⟨n,p,s,d⟩
  exact (arbitrary h s d).1.trans (arbitrary h s d).2.symm

theorem half_upper (h : G.Connected) (k : ℕ) : online G k ≤ gamma G (k/2) := by
  obtain ⟨p,c⟩ := gamma_spec G (k/2)
  let S (q : Post V (gamma G (k/2))) := ∀ i, G.dist (p i) (q i) ≤ k/2
  apply online_le
  refine ⟨S,⟨p,fun _ => by simp⟩,?_⟩
  intro q b x
  obtain ⟨i,t⟩ := c x
  let r (j) := if j=i then x else q j
  have a : S r := by
    intro j
    by_cases e : j=i
    · simpa [r,e] using t
    · simpa [r,e] using b j
  refine ⟨r,a,?_,i,by simp [r]⟩
  intro j
  have u := triangle h (q j) (p j) (r j)
  rw [dist_comm (u:=q j) (v:=p j)] at u
  have := a j
  have := b j
  omega

end Guards
