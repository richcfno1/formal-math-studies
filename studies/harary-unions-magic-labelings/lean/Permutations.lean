import Tables
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

namespace Magic

abbrev RunPerm (q : ℕ) := Fin 2 → Equiv.Perm (Fin q)
abbrev Choice (q r : ℕ) := Equiv.Perm (Fin (2*q+r)) × RunPerm q

variable {q r t : ℕ}

def moved (p : RunPerm q) (r : ℕ) (i : Fin (2*q+r)) : Fin (2*q+r) :=
  (part q r).symm (match part q r i with
    | .inl (k,j) => .inl (k,p k j)
    | .inr s => .inr s)

theorem move_long (p : RunPerm q) {i : Fin (2*q+r)} {k : Fin 2} {j : Fin q}
    (h : part q r i=.inl (k,j)) :
    part q r (moved p r i)=.inl (k,p k j) := by simp [moved,h]

theorem move_short (p : RunPerm q) {i : Fin (2*q+r)} {s : Fin r}
    (h : part q r i=.inr s) : moved p r i=i := by
  unfold moved
  rw [h]
  exact (part q r).symm_apply_eq.mpr h.symm

theorem move_inj (p : RunPerm q) : Function.Injective (moved p r) := by
  intro i j h
  apply (part q r).injective
  unfold moved at h
  have z := (part q r).symm.injective h
  cases u : part q r i with
  | inl a =>
    obtain ⟨k,x⟩ := a
    cases v : part q r j with
    | inl b =>
      obtain ⟨l,y⟩ := b
      simp only [u,v,Sum.inl.injEq,Prod.mk.injEq] at z
      obtain ⟨rfl,h⟩ := z
      rw [(p _).injective h]
    | inr s => simp [u,v] at z
  | inr a =>
    cases v : part q r j with
    | inl b => obtain ⟨l,y⟩ := b; simp [u,v] at z
    | inr b => simpa [u,v] using z

def mid (j : Fin 6) := decide (j=2 ∨ j=3)

def shuffle (p : Choice q r) (i : Fin (2*q+r)) (j : Fin 6) :=
  if mid j then p.1 i else moved p.2 r (p.1 i)

def vary (x : Edge (2*q+r) → ℕ) (p : Choice q r) (e : Edge (2*q+r)) :=
  x (shuffle p e.1 e.2,e.2)

def shift (y : Vertex (2*q+r) → ℕ) (p : Choice q r) (v : Vertex (2*q+r)) :=
  y (p.1 v.1,v.2)

theorem varyRank {x : Edge (2*q+r) → ℕ} (a : Rank (6*(2*q+r)) x) (p : Choice q r) :
    Rank (6*(2*q+r)) (vary x p) := by
  refine ⟨fun _ => a.1 _,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨t,e⟩ := Prod.mk.inj (a.2 h)
  change u=v at e
  subst v
  refine Prod.ext (p.1.injective ?_) rfl
  change shuffle p i u=shuffle p j u at t
  unfold shuffle at t
  split at t
  · exact t
  exact move_inj _ t

theorem shiftRank {y : Vertex (2*q+r) → ℕ} (a : Rank (4*(2*q+r)) y) (p : Choice q r) :
    Rank (4*(2*q+r)) (shift y p) := by
  refine ⟨fun _ => a.1 _,?_⟩
  intro i j h
  obtain ⟨t,e⟩ := Prod.mk.inj (a.2 h)
  exact Prod.ext (p.1.injective t) e

theorem distinct {x : Edge (2*q+r) → ℕ} (a : Rank (6*(2*q+r)) x) :
    Function.Injective (vary x) := by
  rintro ⟨σ,p⟩ ⟨τ,w⟩ h
  have u (i j) := (Prod.mk.inj (a.2 (congrFun h (i,j)))).1
  have e : σ=τ := Equiv.ext fun i => u i 2
  subst τ
  refine Prod.ext rfl ?_
  change p=w
  funext k
  apply Equiv.ext
  intro j
  obtain ⟨i,d⟩ := (part q r).surjective (.inl (k,j))
  obtain ⟨l,g⟩ := σ.surjective i
  have H : moved p r (σ l)=moved w r (σ l) := u l 0
  rw [g] at H
  have t := congrArg (part q r) H
  rw [move_long _ d,move_long _ d] at t
  exact (Prod.mk.inj (Sum.inl.inj t)).2

end Magic
