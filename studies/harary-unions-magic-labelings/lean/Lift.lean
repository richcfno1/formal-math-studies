import Harary

namespace Magic.Harary

variable {k t d n : ℕ} {α : Type}

def grow (f : Fin t × Fin d → ℕ) (p : α → (Fin t × Fin d) × Fin k) (i : α) :=
  f (p i).1*k+(p i).2.val

theorem expand {f : Fin t × Fin d → ℕ} (u : Rank n f)
    {p : α → (Fin t × Fin d) × Fin k} (h : Function.Injective p) :
    Rank (n*k) (grow f p) := by
  constructor
  · intro i
    have w := Nat.mul_le_mul_right k (show f (p i).1 + 1 ≤ n from u.1 _)
    rw [Nat.add_mul,one_mul] at w
    unfold grow
    omega
  intro i j z
  have l (a b) (g : grow f p a=grow f p b) : f (p b).1 ≤ f (p a).1 := by
    by_contra x
    have w := Nat.mul_le_mul_right k (show f (p a).1+1 ≤ f (p b).1 by omega)
    rw [Nat.add_mul,one_mul] at w
    unfold grow at g
    omega
  have a := le_antisymm (l j i z.symm) (l i j z)
  unfold grow at z
  rw [a] at z
  exact h (Prod.ext (u.2 a) (Fin.ext (Nat.add_left_cancel z)))

def vkey (v : V t (2*k)) : Vertex t × Fin k := ((v.1,row v.2),free v.2)

def ekey : E t (2*k) → Edge t × Fin k
  | .inl (i,j) => ((i,(ringKey j).1),(ringKey j).2)
  | .inr (i,j) => ((i,(chordKey j).1),(chordKey j).2)

theorem ev (h : k%2=1) : Function.Injective (vkey (t:=t) (k:=k)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  obtain ⟨⟨a,b⟩,c⟩ : (i=j ∧ row u=row v) ∧ free u=free v := by
    simpa only [vkey,Prod.mk.injEq] using eq
  exact Prod.ext a (vertex_inj h (Prod.ext b c))

theorem ee (h : k%2=1) : Function.Injective (ekey (t:=t) (k:=k)) := by
  rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) eq <;>
    simp only [ekey,Prod.mk.injEq] at eq <;> obtain ⟨⟨a,b⟩,c⟩ := eq
  · exact congrArg Sum.inl (Prod.ext a (ring_inj h (Prod.ext b c)))
  · exact (disjoint _ _ (Prod.ext b c)).elim
  · exact (disjoint _ _ (Prod.ext b.symm c.symm)).elim
  exact congrArg Sum.inr (Prod.ext a (chord_inj (Prod.ext b c)))

theorem projection (i : Fin (2*(2*k))) :
    row (prev i)=(![3,0,1,2] : Fin 4 → Fin 4) (row i) ∧
    chordEdge (diag i)=(![2,3,2,3] : Fin 4 → Fin 6) (row i) := by
  have H : (row i).val=i.val%4 := rfl
  generalize ht : row i=t
  rw [ht] at H
  clear ht
  fin_cases t
  · change (0 : ℕ)=i.val%4 at H
    constructor <;> apply Fin.ext <;> norm_num [row,prev,chordEdge,diag] <;> split_ifs <;> omega
  · change (1 : ℕ)=i.val%4 at H
    constructor <;> apply Fin.ext <;> norm_num [row,prev,chordEdge,diag] <;> split_ifs <;> omega
  · change (2 : ℕ)=i.val%4 at H
    constructor <;> apply Fin.ext <;> norm_num [row,prev,chordEdge,diag] <;> split_ifs <;> omega
  · change (3 : ℕ)=i.val%4 at H
    constructor <;> apply Fin.ext <;> norm_num [row,prev,chordEdge,diag] <;> split_ifs <;> omega

theorem complementary (i : Fin (2*(2*k))) :
    (residue i).val+(residue (prev i)).val+(chordKey (diag i)).2.val+1=
      k+(free i).val := by
  have e : (chordKey (diag i)).2=(residue i).rev := rfl
  rw [e,Fin.val_rev]
  unfold free
  split
  · have p : (residue (prev i)).val=(residue i).val := by
      rw [residueEq,residueEq]
      simp only [prev]
      split_ifs <;> omega
    omega
  omega

theorem edge_sum {x : Edge t → ℕ} {y : Vertex t → ℕ} (s : SumRule x y)
    (i : Fin t) (j : Fin (2*(2*k))) :
    x (i,(ringKey j).1)+x (i,(ringKey (prev j)).1)+x (i,(chordKey (diag j)).1)+1=
      7*t+y (i,row j) := by
  obtain ⟨p,u⟩ := projection j
  simp only [ringKey,chordKey,p,u]
  have g := s i (row j)
  generalize row j=l at *
  fin_cases l <;> norm_num [ringEdge,star] at g ⊢ <;> omega

theorem transferred {x : Edge t → ℕ} {y : Vertex t → ℕ} (s : SumRule x y)
    (i : Fin t) (j : Fin (2*(2*k))) :
    grow x ekey (.inl (i,j)) + grow x ekey (.inl (i,prev j)) +
      grow x ekey (.inr (i,diag j)) + 1=7*(t*k)+grow y vkey (i,j) := by
  have a := edge_sum s i j
  have b := complementary j
  simp only [grow,ekey,vkey]
  change (ringKey j).2.val+(ringKey (prev j)).2.val+(chordKey (diag j)).2.val+1=
    k+(free j).val at b
  linear_combination k*a + b

end Magic.Harary
