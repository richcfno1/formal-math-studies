import Criterion
import Mathlib.Data.Nat.Prime.Factorial

namespace Lights

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {l n m : ℕ}

def sizes (n l : ℕ) : Set ℕ :=
  {m | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V=n ∧ Winnable G l ∧ edges G=m}

noncomputable def maximum (n l : ℕ) := sSup (sizes n l)

theorem upper (n l : ℕ) : BddAbove (sizes n l) := by
  refine ⟨n.choose 2,?_⟩
  rintro _ ⟨V,t,G,rfl,_,rfl⟩
  exact bounded G

theorem lower (c : Fintype.card V=n) (h : Winnable G l) : edges G ≤ maximum n l :=
  le_csSup (upper n l) (show edges G ∈ sizes n l from ⟨V,_,G,c,h,rfl⟩)

theorem attained (c : Fintype.card V=n) (h : Winnable G l) :
    maximum n l ∈ sizes n l := Nat.sSup_mem ⟨_,V,_,G,c,h,rfl⟩ (upper n l)

theorem isolated [NeZero l] [Nontrivial (ZMod l)] (h : Winnable Gᶜ l)
    {u v : V} (a : G.degree u=0) (b : G.degree v=0) : u=v := by
  obtain ⟨x,e⟩ := winnable_iff.mp h (Pi.single u 1)
  have z (w : V) (d : G.degree w=0) : around G x w=0 := by
    have s : G.neighborFinset w=∅ := Finset.card_eq_zero.mp (by simpa using d)
    simp [around,s]
  have p := (row G x u).trans (row G x v).symm
  rw [z u a,z v b,e] at p
  by_contra ne
  simp [Ne.symm ne] at p

theorem sparse [NeZero l] [Nontrivial (ZMod l)] (h : Winnable Gᶜ l) :
    Fintype.card V ≤ 2*edges G+1 := by
  by_cases e : ∃ u,G.degree u=0
  · obtain ⟨u,d⟩ := e
    have a (v) : 1 ≤ G.degree v + if u=v then 1 else 0 := by
      by_cases t : G.degree v=0
      · simp [isolated h d t]
      · split <;> omega
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => a v)
    simpa [Finset.sum_add_distrib,sum_degree] using s
  · push Not at e
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => Nat.one_le_iff_ne_zero.mpr (e v))
    simp [sum_degree] at s
    omega

theorem ceiling [NeZero l] [Nontrivial (ZMod l)] (a : m ∈ sizes n l) :
    m+n/2 ≤ n.choose 2 := by
  obtain ⟨V,t,G,rfl,h,rfl⟩ := a
  have q := sparse (G:=Gᶜ) (l:=l) (by simpa)
  have r := complement_edges G
  omega

def First (n l k : ℕ) :=
  (n-2*k-1).Coprime l ∧ ∀ j, j<k → ¬(n-2*j-1).Coprime l

def predicted (n k : ℕ) := n.choose 2-(n/2+k)

def Pendant (H : SimpleGraph V) :=
  ∃ (U : Type) (B : SimpleGraph U) (f : (U × Bool) ≃ V),
    ∀ i j a b, H.Adj (f (i,a)) (f (j,b)) ↔
      ((a=false ∧ b=false ∧ B.Adj i j) ∨ (i=j ∧ a≠b))

def Extremal (G : SimpleGraph V) (l : ℕ) :=
  Winnable G l ∧ edges G=maximum (Fintype.card V) l

def CountClaim := ∀ n l k : ℕ, 2 ≤ n → 2 ≤ l → Even n → Even l → First n l k →
  maximum n l=predicted n k

def ShapeClaim := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (l k : ℕ),
  2 ≤ Fintype.card V → 2 ≤ l → Even (Fintype.card V) → Even l →
  First (Fintype.card V) l k →
  (Extremal G l ↔ edges G=predicted (Fintype.card V) k ∧ Pendant Gᶜ)

def Conjecture1 := CountClaim ∧ ShapeClaim

end Lights
