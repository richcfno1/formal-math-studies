import FourPoint

namespace Guards

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

abbrev Post (V : Type) (n : ℕ) := Fin n → V

def Covers (G : SimpleGraph V) (k : ℕ) (p : Post V n) :=
  ∀ v, ∃ i, G.dist (p i) v ≤ k

def Shift (G : SimpleGraph V) (k : ℕ) (p q : Post V n) :=
  ∀ i, G.dist (p i) (q i) ≤ k

def Served (G : SimpleGraph V) (k : ℕ) {n : ℕ} (p : Post V n) : List V → Prop
  | [] => True
  | v::l => ∃ q, Shift G k p q ∧ (∃ i, q i=v) ∧ Served G k q l

def Static (G : SimpleGraph V) (k n : ℕ) := ∃ p : Post V n, Covers G k p

def Schedule (G : SimpleGraph V) (k n : ℕ) :=
  ∃ p : Post V n, ∀ l, Served G k p l

def Live (G : SimpleGraph V) (k : ℕ) (S : Post V n → Prop) :=
  ∀ p, S p → ∀ v, ∃ q, S q ∧ Shift G k p q ∧ ∃ i, q i=v

def Strategy (G : SimpleGraph V) (k n : ℕ) :=
  ∃ S : Post V n → Prop, (∃ p, S p) ∧ Live G k S

def Pairs (G : SimpleGraph V) (k n : ℕ) :=
  ∀ x y : V, ∃ p q : Post V n, Covers G k p ∧ Covers G k q ∧ Shift G k p q ∧
    (∃ i, p i=x) ∧ ∃ i, q i=y

theorem live_covers {S : Post V n → Prop} (h : Live G k S) {p : Post V n} (hp : S p) :
    Covers G k p := by
  intro v
  obtain ⟨q,_,e,i,rfl⟩ := h p hp v
  exact ⟨i,e i⟩

theorem live_served {S : Post V n → Prop} (h : Live G k S) {p : Post V n} (hp : S p)
    (l : List V) : Served G k p l := by
  induction l generalizing p with
  | nil => exact trivial
  | cons v l ih =>
    obtain ⟨q,hq,d,t⟩ := h p hp v
    exact ⟨q,d,t,ih hq⟩

theorem schedule_of_strategy (h : Strategy G k n) : Schedule G k n := by
  obtain ⟨_,⟨p,hp⟩,h⟩ := h
  exact ⟨p,live_served h hp⟩

theorem pairs_of_strategy (h : Strategy G k n) : Pairs G k n := by
  obtain ⟨_,⟨u,hu⟩,h⟩ := h
  intro x y
  obtain ⟨p,hp,_,a⟩ := h u hu x
  obtain ⟨q,hq,b,c⟩ := h p hp y
  exact ⟨p,q,live_covers h hp,live_covers h hq,b,a,c⟩

theorem static_of_schedule (h : Schedule G k n) : Static G k n := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,fun v => ?_⟩
  obtain ⟨q,d,⟨i,rfl⟩,_⟩ := h [v]
  exact ⟨i,d i⟩

theorem static_of_pairs (h : Pairs G k n) (a : V) : Static G k n := by
  obtain ⟨p,_,d,_⟩ := h a a
  exact ⟨p,d⟩

variable [Fintype V]

theorem all_strategy (G : SimpleGraph V) (k : ℕ) : Strategy G k (Fintype.card V) := by
  let e := Fintype.equivFin V
  refine ⟨fun p => p=e.symm,⟨e.symm,rfl⟩,?_⟩
  rintro p rfl v
  exact ⟨e.symm,rfl,fun i => by simp,e v,by simp⟩

theorem has_static (G : SimpleGraph V) (k : ℕ) : ∃ n, Static G k n :=
  ⟨_,static_of_schedule (schedule_of_strategy (all_strategy G k))⟩

theorem has_schedule (G : SimpleGraph V) (k : ℕ) : ∃ n, Schedule G k n :=
  ⟨_,schedule_of_strategy (all_strategy G k)⟩

theorem has_strategy (G : SimpleGraph V) (k : ℕ) : ∃ n, Strategy G k n :=
  ⟨_,all_strategy G k⟩

noncomputable def gamma (G : SimpleGraph V) (k : ℕ) := Nat.find (has_static G k)

noncomputable def offline (G : SimpleGraph V) (k : ℕ) := Nat.find (has_schedule G k)

noncomputable def online (G : SimpleGraph V) (k : ℕ) := Nat.find (has_strategy G k)

theorem gamma_spec (G : SimpleGraph V) (k : ℕ) : Static G k (gamma G k) :=
  Nat.find_spec (has_static G k)

theorem offline_spec (G : SimpleGraph V) (k : ℕ) : Schedule G k (offline G k) :=
  Nat.find_spec (has_schedule G k)

theorem online_spec (G : SimpleGraph V) (k : ℕ) : Strategy G k (online G k) :=
  Nat.find_spec (has_strategy G k)

theorem gamma_le (h : Static G k n) : gamma G k ≤ n := Nat.find_min' (has_static G k) h

theorem offline_le (h : Schedule G k n) : offline G k ≤ n := Nat.find_min' (has_schedule G k) h

theorem online_le (h : Strategy G k n) : online G k ≤ n := Nat.find_min' (has_strategy G k) h

theorem gamma_le_offline (G : SimpleGraph V) (k : ℕ) : gamma G k ≤ offline G k :=
  gamma_le (static_of_schedule (offline_spec G k))

theorem offline_le_online (G : SimpleGraph V) (k : ℕ) : offline G k ≤ online G k :=
  offline_le (schedule_of_strategy (online_spec G k))

theorem gamma_le_online (G : SimpleGraph V) (k : ℕ) : gamma G k ≤ online G k :=
  (gamma_le_offline G k).trans (offline_le_online G k)

end Guards
