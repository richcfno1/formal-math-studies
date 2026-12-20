import Model

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n D : ℕ}

theorem isoValue (h : G.IsTree) (d : 1 ≤ D) (m : D+3 ≤ n)
    (i : G ≃g F n D) : TSO G = rate n D := by
  have size : Fintype.card V=n := by rw [i.card_eq,Fintype.card_fin]
  obtain ⟨o,a⟩ := i.surjective ⟨0,by omega⟩
  obtain ⟨R,v⟩ := rootAt h o
  have p : (i R.root).val=0 := by rw [v,a]
  have c : G.degree R.root=D := by rw [← i.degree_eq,Model.centerD d m p]
  have t (x : V) (e : x ≠ R.root) : (i x).val ≠ 0 := by
    intro j
    exact e (i.injective (by omega))
  have l (x : V) (z : (i x).val ≠ 0) :
      G.degree x=if (i x).val < n-D then 2 else 1 := by rw [← i.degree_eq,Model.otherD d z]
  have key (x : V) : x ∈ R.active ↔ (i x).val=1 := by
    rw [R.onActive,← i.map_adj_iff,Model.centerNbr m p]
    by_cases q : (i x).val=0
    · omega
    rw [l x q]
    split <;> omega
  rw [← size,← c]
  apply R.sharp
  · obtain ⟨y,u⟩ := i.surjective ⟨1,by omega⟩
    refine card_eq_one.mpr ⟨y,?_⟩
    ext w
    rw [key,mem_singleton,← i.injective.eq_iff,u,Fin.ext_iff]
  · intro w z
    rw [l w (t w z)]
    split <;> omega
  intro x z j k
  have r := (key x).mp j
  have f := t z (R.kid.mp k).1
  have u := i.map_adj_iff.mpr (R.child k).1
  simp only [F] at u
  rw [l z f]
  split <;> omega

theorem value (d : 1 ≤ D) (m : D+3 ≤ n) : TSO (F n D)=rate n D :=
  isoValue (Model.modelTree d m) d m Iso.refl

theorem maximum (d : 3 ≤ D) (m : D+3 ≤ n) : (F n D).maxDegree=D := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,e⟩ := (F n D).exists_maximal_degree_vertex
  have h := (F n D).degree_le_maxDegree ⟨0,by omega⟩
  rw [Model.centerD (by omega) m rfl] at h
  by_cases z : v.val=0
  · rw [e,Model.centerD (by omega) m z]
  rw [Model.otherD (by omega) z] at e
  split at e <;> omega

end
end Spider
