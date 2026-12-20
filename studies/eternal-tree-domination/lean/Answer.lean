import Unbounded

namespace Guards

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

def Kept (G : SimpleGraph V) (k : ℕ) {n : ℕ} (p : Post V n) : List V → Prop
  | [] => Covers G k p
  | v::l => Covers G k p ∧ ∃ q, Shift G k p q ∧ (∃ i, q i=v) ∧ Kept G k q l

def Guarded (G : SimpleGraph V) (k n : ℕ) :=
  ∃ p : Post V n, ∀ l, Kept G k p l

theorem live_kept {S : Post V n → Prop} (h : Live G k S) {p : Post V n} (hp : S p)
    (l : List V) : Kept G k p l := by
  induction l generalizing p with
  | nil => exact live_covers h hp
  | cons x l ih =>
    obtain ⟨q,a,b,t⟩ := h p hp x
    exact ⟨live_covers h hp,q,b,t,ih a⟩

theorem guarded_of_strategy (h : Strategy G k n) : Guarded G k n := by
  obtain ⟨S,⟨p,t⟩,b⟩ := h
  exact ⟨p,live_kept b t⟩

theorem pairs_of_guarded (h : Guarded G k n) : Pairs G k n := by
  obtain ⟨u,d⟩ := h
  intro x y
  obtain ⟨_,p,_,t,a,q,b,r,c⟩ := d [x,y]
  exact ⟨p,q,a,c,b,t,r⟩

theorem guarded_iff [Fintype V] (h : G.IsTree) :
    Guarded G k (gamma G k) ↔ gamma G k=online G k := by
  obtain ⟨p,s⟩ := maximum h k
  refine ⟨fun u => (classification h s).mpr ((pair_iff h s).mp (pairs_of_guarded u)),?_⟩
  intro e
  rw [e]
  exact guarded_of_strategy (online_spec _ _)

def Claim (E : ∀ {V : Type} [Fintype V], SimpleGraph V → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.IsTree → gamma G k=E G k →
    E G k=gamma G (k/2)

def Conjecture82 : Prop := ∀ k : ℕ, 2<k → Claim (@offline) k

def GameConjecture : Prop := ∀ k : ℕ, 2<k → Claim (@online) k

theorem literal_failure (k : ℕ) (h : 2 ≤ k) : ¬ Claim (@offline) k := by
  intro c
  obtain ⟨a,b,t⟩ := Uneven.unbounded 1 h
  have d := c _ (Uneven.tree_net 1 k) (a.trans b.symm)
  omega

theorem online_iff (k : ℕ) : Claim (@online) k ↔ k%2=0 := by
  constructor
  · intro c
    by_contra t
    obtain ⟨a,b,d⟩ := Spider.ray k (by omega)
    have z := c _ (Spider.isTree 1 k) (a.trans b.symm)
    omega
  · intro r V _ G h e
    exact e.symm.trans ((even h r).mp e)

theorem counterexample : ¬Conjecture82 := fun h =>
  literal_failure 3 (by decide) (h 3 (by decide))

theorem game_counterexample : ¬GameConjecture := fun h =>
  (show (3:ℕ)%2≠0 by decide) ((online_iff 3).mp (h 3 (by decide)))

end Guards
