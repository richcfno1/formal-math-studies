import Uniform

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {H : SimpleGraph V}

theorem setTriple (u : Triple G) (k : Gᶜ.edgeFinset.card = 3) :
    ∃ S : Finset V, S.card=3 ∧ ∀ a b, Gᶜ.Adj a b ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨x,y,z,p,q,r⟩ := u
  have a := p.ne
  have b := q.ne
  have c := r.ne
  let E := ({s(x,y),s(x,z),s(y,z)} : Finset (Sym2 V))
  have count : E.card=3 := by simp [E,a,b,c,c.symm]
  have sub : E ⊆ Gᶜ.edgeFinset := by simp [E,Finset.insert_subset_iff,p,q,r]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨{x,y,z},by simp [a,b,c],fun i j => ?_⟩
  have k : Gᶜ.Adj i j ↔ s(i,j) ∈ Gᶜ.edgeFinset := by simp
  rw [k,← eq]
  simp only [E,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
  grind

theorem triangleIso (u : Triple G) (v : Triple H) (k : Gᶜ.edgeFinset.card = 3)
    (l : Hᶜ.edgeFinset.card = 3) : Nonempty (G ≃g H) := by
  obtain ⟨s,a,r⟩ := setTriple u k
  obtain ⟨t,b,w⟩ := setTriple v l
  obtain ⟨f,p⟩ := Equiv.Perm.exists_map_finset_eq s t (a.trans b.symm)
  have m (x : V) : f x ∈ t ↔ x ∈ s := by rw [← p]; simp
  have z (x y : V) : Gᶜ.Adj x y ↔ Hᶜ.Adj (f x) (f y) := by
    rw [r,w,m,m]
    simp
  refine ⟨⟨f,?_⟩⟩
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  by_cases eq : x=y
  · simp [eq]
  apply not_iff_not.mp
  simpa [compl_adj,eq] using (z x y).symm

theorem exactlyThree (n : 5 ≤ Fintype.card V) (a : Class G (size (Fintype.card V) 3)) :
    Gᶜ.edgeFinset.card = 3 := by
  have s := complement G
  have p := (admissible (t:=3) le_rfl n).1
  have h := a.2
  unfold size at h p
  omega

theorem bestSecond {e : ℝ} (n : 5 ≤ Fintype.card V) (p : Small (Fintype.card V) e)
    (g : Class G (size (Fintype.card V) 3)) :
    Test G (size (Fintype.card V) 3) ((1-e)/2) e ↔ Triple G := by
  constructor
  · intro w
    by_contra d
    obtain ⟨H,a,b⟩ := (centers (t:=3) le_rfl n).2
    exact (winsAtSecond (g.2.trans a.2.symm) d b p).not_ge (w H a)
  intro t H a
  by_cases u : Triple H
  · obtain ⟨i⟩ := triangleIso u t (exactlyThree n a) (exactlyThree n g)
    exact (sameProb i _ _).le
  exact (winsAtSecond (a.2.trans g.2.symm) u t p).le

end
end FRel
