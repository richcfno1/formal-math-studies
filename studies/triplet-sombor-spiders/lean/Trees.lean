import Compare

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- One specified large vertex suffices, whether or not it has largest degree. -/
theorem rootedBound (h : G.IsTree) (x : V)
    (d : 3 ≤ G.degree x) (m : G.degree x+3 ≤ Fintype.card V) :
    TSO (F (Fintype.card V) (G.degree x)) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) (G.degree x)) ↔
      Nonempty (G ≃g F (Fintype.card V) (G.degree x))) := by
  obtain ⟨R,rfl⟩ := rootAt h x
  rw [value (by omega) m]
  refine ⟨R.lower d (by omega),?_,?_⟩
  · intro e
    obtain ⟨a,b⟩ := R.rigid d (by omega) e
    exact R.recognize a b
  rintro ⟨i⟩
  exact isoValue h (by omega) m i

theorem fixedTree (h : G.IsTree)
    (d : 3 ≤ G.maxDegree) (m : G.maxDegree+3 ≤ Fintype.card V) :
    TSO (F (Fintype.card V) G.maxDegree) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) G.maxDegree) ↔
      Nonempty (G ≃g F (Fintype.card V) G.maxDegree)) := by
  have := h.connected.nonempty
  obtain ⟨v,e⟩ := G.exists_maximal_degree_vertex
  rw [e] at d m ⊢
  exact rootedBound h v d m

theorem nonpath (h : G.IsTree) (s : 6 ≤ Fintype.card V)
    (p : ¬Nonempty (G ≃g pathGraph (Fintype.card V))) :
    TSO (F (Fintype.card V) 3) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) 3) ↔ Nonempty (G ≃g F (Fintype.card V) 3)) := by
  have a : ∃ x, 3 ≤ G.degree x := by
    by_contra! t
    exact p (smallTree h (by omega) fun x => by have := t x; omega)
  obtain ⟨x,d⟩ := a
  by_cases r : G.degree x=3
  · have e := rootedBound h x d (by omega)
    rw [r] at e
    exact e
  rw [value (by decide) (by omega)]
  have j := uniform h s x (by omega)
  exact ⟨j.le,fun k => (j.ne k.symm).elim,fun ⟨i⟩ => isoValue h (by decide) (by omega) i⟩

theorem pathDegrees (n : ℕ) [DecidableRel (pathGraph n).Adj] (x : Fin n) : (pathGraph n).degree x ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  let f : Fin n → Bool := fun y => decide (x.val < y.val)
  have h : Set.InjOn f (↑((pathGraph n).neighborFinset x)) := by
    intro u hu v hv h
    simp only [Finset.mem_coe,mem_neighborFinset,pathGraph_adj] at hu hv
    apply Fin.ext
    simp [f] at h
    omega
  have p := Finset.card_le_univ (((pathGraph n).neighborFinset x).image f)
  simpa [Finset.card_image_of_injOn h] using p


theorem admissible {n D : ℕ} (d : 3 ≤ D) (m : D+3 ≤ n) :
    (F n D).IsTree ∧ (F n D).maxDegree=D ∧ ¬Nonempty (F n D ≃g pathGraph n) := by
  refine ⟨Model.modelTree (by omega) m,maximum d m,?_⟩
  rintro ⟨i⟩
  let o : Fin n := ⟨0,by omega⟩
  have t := i.degree_eq o
  rw [Model.centerD (by omega) m (o:=o) rfl] at t
  have := pathDegrees n (i o)
  omega

end
end Spider
