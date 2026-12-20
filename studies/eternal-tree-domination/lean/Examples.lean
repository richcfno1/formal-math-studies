import Arms
import Rotation

namespace Guards
namespace Spider

open SimpleGraph

theorem ray_diam (k : ℕ) (x y : V 1 k) : (tree 1 k).dist x y ≤ k := by
  rcases x with _|⟨i,a⟩
  · rw [radius]
    exact size _
  rcases y with _|⟨j,b⟩
  · rw [dist_comm,radius]
    exact size _
  have s : i=j := Subsingleton.elim _ _
  subst j
  exact (length i a b).trans (by omega)

theorem ray (k : ℕ) (e : k%2=1) :
    gamma (tree 1 k) k=1 ∧ online (tree 1 k) k=1 ∧ gamma (tree 1 k) (k/2)=2 := by
  let p : Post (V 1 k) 1 := fun _ => none
  have s : Separated (tree 1 k) k p := by
    intro i j ne
    exact (ne (Subsingleton.elim _ _)).elim
  have b : Partition (tree 1 k) k p :=
    ⟨fun v => ⟨0,ray_diam _ _ _⟩,fun _ x y _ _ => ray_diam k x y⟩
  obtain ⟨u,v⟩ := arbitrary (isTree _ _) s b
  have t := doubled (isTree 1 k) (u.trans v.symm)
  have d := packing_bound (connected 1 k) (outer (k/2) (by omega))
  exact ⟨u,v,by omega⟩

theorem first_step (m k : ℕ) (i : Fin m) (j : Fin (k+1)) :
    (tree m (k+1)).dist (pt i 0) (pt i j) ≤ k :=
  (length _ _ _).trans (by simp; omega)

theorem tripod (k : ℕ) (h : 2 ≤ k) :
    gamma (tree 3 (k+1)) k=3 ∧ offline (tree 3 (k+1)) k=3 ∧
      online (tree 3 (k+1)) k=4 ∧ gamma (tree 3 (k+1)) (k/2)=4 := by
  let G := tree 3 (k+1)
  let p : Post (V 3 (k+1)) 3 := fun i => pt i 0
  have a : Covers G k p := by
    rintro (_|⟨i,x⟩)
    · exact ⟨0,by rw [dist_comm]; simp [G,p,pt,radius,depth]; omega⟩
    · exact ⟨i,first_step _ _ _ _⟩
  have d (x y) : G.dist x y ≤ 3*k := (diameter x y).trans (by omega)
  have b (i y) : G.dist (p i) y ≤ 2*k := by
    have f := triangle (connected 3 (k+1)) (p i) none y
    rw [dist_comm (u:=p i) (v:=none),radius,radius,show depth (p i)=1 by rfl] at f
    exact f.trans (by have := size y; omega)
  have u := offline_le (three (connected _ _) d p a b)
  have s : Separated G k (fun i => pt i (Fin.last k)) := ends (by omega)
  have v := packing_bound (connected _ _) s
  have w := gamma_le_offline G k
  have z := offline_le_online G k
  have e := half 3 k h
  have o := half_upper (connected 3 (k+1)) k
  have f : online G k ≠ 3 := by
    intro t
    have j := online_spec G k
    rw [t] at j
    obtain ⟨i,l⟩ := complete (connected _ _) s (pairs_of_strategy j) none
    rw [dist_comm] at l
    simp [pt,radius,depth] at l
  unfold G at *
  omega

end Spider
end Guards
