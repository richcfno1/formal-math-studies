import Spider

namespace Guards
namespace Spider

open SimpleGraph

variable {m l : ℕ}

def pt (i : Fin m) (x : Fin l) : V m l := some (i,x)

theorem along (i : Fin m) (x y : Fin l) (p : x.val ≤ y.val) :
    (tree m l).dist (pt i x) (pt i y) ≤ y.val-x.val := by
  by_cases h : x=y
  · subst y
    simp
  let z : Fin l := ⟨y.val-1,by omega⟩
  have b : parent (i,y)=pt i z := by simp [parent,pt,z,show y.val≠0 by omega]
  have a : (tree m l).Adj (pt i z) (pt i y) := by rw [← b]; exact (edge _).symm
  have t := triangle (connected m l) (pt i x) (pt i z) (pt i y)
  rw [dist_eq_one_iff_adj.mpr a] at t
  have s : z.val=y.val-1 := rfl
  have d := along i x z (by omega)
  omega
termination_by y.val
decreasing_by simp; omega

theorem length (i : Fin m) (x y : Fin l) :
    (tree m l).dist (pt i x) (pt i y) ≤ x.val-y.val+(y.val-x.val) := by
  rcases le_total x.val y.val with a|a
  · have := along i x y a
    omega
  · rw [dist_comm]
    have := along i y x a
    omega

theorem ends (hl : 0<l) :
    Separated (tree m l) (l-1) (fun i => pt i ⟨l-1,by omega⟩) := by
  intro i j e
  have d := lower (pt i (⟨l-1,by omega⟩ : Fin l)) (pt j ⟨l-1,by omega⟩)
  simp [pt,D,e] at d
  simp [pt]
  omega

def terminals (m l : ℕ) (h : 0<l) : Post (V m l) (m+1) :=
  Fin.cons none (fun i => pt i ⟨l-1,by omega⟩)

theorem outer (r : ℕ) (e : 2*r<l) :
    Separated (tree m l) r (terminals m l (by omega)) := by
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · simp [terminals,pt,radius,depth]
    omega
  · rw [dist_comm]
    simp [terminals,pt,radius,depth]
    omega
  · have a := ends (m:=m) (l:=l) (by omega) _ _ (fun c => ne (congrArg Fin.succ c))
    simp [terminals] at *
    omega

theorem half_cover (k : ℕ) (h : 2 ≤ k) : Static (tree m (k+1)) (k/2) (m+1) := by
  let a : Fin (k+1) := ⟨k-k/2,by omega⟩
  let p : Post (V m (k+1)) (m+1) := Fin.cons none (fun i => pt i a)
  refine ⟨p,?_⟩
  rintro (_|⟨i,x⟩)
  · exact ⟨0,by simp [p]⟩
  by_cases t : x.val=0
  · exact ⟨0,by simp [p,radius,depth,t]; omega⟩
  refine ⟨i.succ,?_⟩
  rw [show p i.succ=pt i a by simp [p]]
  exact (length i a x).trans (by simp [a]; omega)

theorem half (m k : ℕ) (h : 2 ≤ k) : gamma (tree m (k+1)) (k/2)=m+1 := by
  exact le_antisymm (gamma_le (half_cover k h))
    (packing_bound (connected m (k+1)) (outer (k/2) (by omega)))

end Spider
end Guards
