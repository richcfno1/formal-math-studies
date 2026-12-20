import Path
import Cap

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem tiny (f : Weight) (h : G.IsTree) (d : Fintype.card V ≤ 2) :
    ti f G = ((Fintype.card V - 1:ℕ):ℝ)*f 1 1 := by
  have z (x y : V) (u : y ∈ G.neighborFinset x) : G.degree x = 1 := by
    have a := Finset.card_pos.mpr (show (G.neighborFinset x).Nonempty from ⟨_,u⟩)
    rw [G.card_neighborFinset_eq_degree] at a
    have := G.degree_lt_card_verts x
    omega
  have k (x : V) : ∑ y ∈ G.neighborFinset x, f (G.degree x) (G.degree y) =
      (G.degree x:ℝ) * f 1 1 := by
    calc
      _ = ∑ _ ∈ G.neighborFinset x, f 1 1 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have q : x ∈ G.neighborFinset y := by
          rw [mem_neighborFinset] at hy ⊢
          exact hy.symm
        rw [z _ _ hy,z _ _ q]
        simp
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
  unfold ti
  have c : G.edgeFinset.card = Fintype.card V-1 := by have := h.card_edgeFinset; omega
  simp_rw [k,← Finset.sum_mul,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,c]
  push_cast
  ring

theorem small (f : Weight) (h : G.IsTree) (d : Fintype.card V ≤ 2) :
    ti f (pathGraph (Fintype.card V)) = ti f G ∧ ti f G = ti f (star (Fintype.card V)) := by
  have : Nonempty V := h.connected.nonempty
  have p : 1 ≤ Fintype.card V := Fintype.card_pos
  have q := starCount _ p
  rw [tiny f h d,tiny f (isTree_pathGraph.mpr (by omega)) (by simpa),
    tiny f (Star.isTree _) (by omega),q,Fintype.card_fin]
  exact ⟨rfl,rfl⟩

theorem premises (n : ℕ) : Premise F n := by
  intro V _ G e h
  subst n
  by_cases d : Fintype.card V ≤ 2
  · obtain ⟨u,v⟩ := small F h d
    obtain ⟨w,y⟩ := small (recip F) h d
    exact ⟨⟨u.le,v.le⟩,y.ge,w.ge⟩
  have n : 3 ≤ Fintype.card V := by omega
  obtain ⟨R⟩ := rootExists h n
  obtain ⟨p,q⟩ := pathValues _ n
  rw [← p,q]
  exact ⟨⟨R.pathBounds.1,R.starBest⟩,R.starLeast,R.pathBounds.2⟩

theorem universal (h : G.IsTree) :
    total F G - total F (star (Fintype.card V)) < 99/10 := by
  by_cases d : Fintype.card V ≤ 2
  · unfold total
    rw [(small F h d).2,(small (recip F) h d).2]
    norm_num
  obtain ⟨R⟩ := rootExists h (by omega)
  exact R.capSum

end
end Gao
