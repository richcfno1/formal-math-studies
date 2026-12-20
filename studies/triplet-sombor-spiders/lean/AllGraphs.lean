import Spanning

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem connectedRoot (h : G.Connected) (x : V)
    (d : 3 ≤ G.degree x) (m : G.degree x+3 ≤ Fintype.card V) :
    TSO (F (Fintype.card V) (G.degree x)) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) (G.degree x)) ↔
      Nonempty (G ≃g F (Fintype.card V) (G.degree x))) := by
  obtain ⟨T,a,b,e⟩ := extend h x
  rcases a.eq_or_lt with rfl|p
  · exact rootedBound b x d m
  have j := (rootedBound b x (by omega) (by omega)).1
  rw [e] at j
  have k := j.trans_lt (strict p b (by omega))
  refine ⟨k.le,fun z => (k.ne z.symm).elim,?_⟩
  rintro ⟨i⟩
  exact (isoValue (i.isTree_iff.mpr (Model.modelTree (by omega) m)) (by omega) m i).trans
    (value (by omega) m).symm

theorem connectedFixed (h : G.Connected)
    (d : 3 ≤ G.maxDegree) (m : G.maxDegree+3 ≤ Fintype.card V) :
    TSO (F (Fintype.card V) G.maxDegree) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) G.maxDegree) ↔
      Nonempty (G ≃g F (Fintype.card V) G.maxDegree)) := by
  have := h.nonempty
  obtain ⟨x,e⟩ := G.exists_maximal_degree_vertex
  rw [e] at d m ⊢
  exact connectedRoot h x d m

theorem pathValue {n : ℕ} (m : 6 ≤ n) (i : G ≃g pathGraph n) :
    TSO G = ((n:ℝ)-4)*base+6 := by
  rw [← F_one] at i
  have z := i.isTree_iff.mpr (Model.modelTree (by decide) (by omega))
  have p : w 2 1 2 = 3 := by norm_num [w,Real.sqrt_eq_iff_mul_self_eq]
  rw [isoValue z (by decide) (by omega) i,rate,crown,gain,loss,p]
  norm_num
  ring

theorem gap {n : ℕ} (m : 6 ≤ n) :
    TSO (pathGraph n) < TSO (F n 3) := by
  have a : 3 < w 3 1 1 := by norm_num [w,Real.lt_sqrt]
  have b : 3 < w 3 2 1 := by norm_num [w,Real.lt_sqrt]
  rw [pathValue m Iso.refl,value (by decide) (by omega),rate,crown,show Nat.choose (3-1) 2=1 by decide]
  push_cast
  linarith [gainBounds (D:=3) (by decide)]

end
end Spider
