import Corners
import Small

namespace Grid

variable {n : ℕ}

def row (n d t : ℕ) :=
  if d < 2 then 0 else if d < 4 then n-1 else if d%2=0 then t else n-1-t

def col (n d t : ℕ) :=
  if d < 4 then (if d%2=0 then t else n-1-t) else if d<6 then 0 else n-1

def firstRow (t : Fin n) : V n := (⟨0,Nat.zero_lt_of_lt t.isLt⟩,t)

theorem positions (hn : 2 ≤ n) {a b : V n} (ha : Corner a) (hb : Corner b)
    (h : D a b=n-1) :
    ∃ d : ℕ, d < 8 ∧ ∀ (t : Fin n) (z : V n), D z a=t.val → D z b=n-1-t.val →
    z.1.val=row n d t.val ∧ z.2.val=col n d t.val := by
  unfold D span at *
  obtain ⟨x|x,y|y⟩ := ha
  all_goals obtain ⟨u|u,v|v⟩ := hb
  all_goals try omega
  · refine ⟨0,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨4,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨1,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨6,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨5,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨2,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨7,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega
  · refine ⟨3,by decide,?_⟩
    intro t z p q
    simp [row,col]
    omega

theorem side (hn : 2 ≤ n) (f : Auto n) :
    ∃ d : ℕ, d < 8 ∧ ∀ t : Fin n, (f.val (firstRow t)).1.val=row n d t.val ∧
      (f.val (firstRow t)).2.val=col n d t.val := by
  let l : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨n-1,by omega⟩
  let a : V n := (l,l)
  let b : V n := (l,u)
  have A : Corner (f.val a) :=
    corner_of_far (y:=f.val (u,u)) (by rw [isometry]; simp [a,l,u,D,span,two_mul])
  have B : Corner (f.val b) :=
    corner_of_far (y:=f.val (u,l)) (by rw [isometry]; simp [b,l,u,D,span,two_mul])
  have C : D (f.val a) (f.val b)=n-1 := by
    rw [isometry]
    simp [a,b,l,u,D,span]
  obtain ⟨d,j,k⟩ := positions hn A B C
  refine ⟨d,j,fun t => k t _ ?_ ?_⟩
  · rw [isometry]
    simp [a,l,D,span,firstRow]
  · rw [isometry]
    simp [b,l,u,D,span,firstRow]
    omega

end Grid
