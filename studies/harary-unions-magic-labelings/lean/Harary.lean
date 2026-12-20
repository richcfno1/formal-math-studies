import Answer

namespace Magic.Harary

abbrev V (t m : ℕ) := Fin t × Fin (2*m)
abbrev E (t m : ℕ) := (Fin t × Fin (2*m)) ⊕ (Fin t × Fin m)

def prev {n : ℕ} (i : Fin n) : Fin n := ⟨if i.val=0 then n-1 else i.val-1, by split <;> omega⟩

def diag {m : ℕ} (i : Fin (2*m)) : Fin m :=
  ⟨if i.val<m then i.val else i.val-m,by split <;> omega⟩

def total {t m : ℕ} (v : V t m → ℕ) (e : E t m → ℕ) (c : ℕ) :=
  Function.Injective (Sum.elim v e) ∧ interval (Sum.elim v e) 0 (5*m*t) ∧
  ∀ i j, v (i,j)+e (.inl (i,j))+e (.inl (i,prev j))+e (.inr (i,diag j))=c

def EdgeFirst (t m c : ℕ) := ∃ v e, total (t:=t) (m:=m) v e c ∧ interval e 0 (3*m*t)

def Conjecture1 := ∀ n t : ℕ, 4 ≤ n → n%8=4 → 2 ≤ t →
    ∃ m c, n=2*m ∧ EdgeFirst t m c

variable {k t : ℕ}

def row {n : ℕ} (i : Fin n) : Fin 4 := ⟨i.val%4,by omega⟩

def ringEdge : Fin 4 → Fin 6 := ![0,5,1,4]

def chordEdge {m : ℕ} (i : Fin m) : Fin 6 := ⟨i.val%2+2,by omega⟩

def residue (i : Fin (2*(2*k))) : Fin k := ⟨(diag i).val/2, by omega⟩

def free (i : Fin (2*(2*k))) : Fin k :=
  if i.val%2=1 then residue i else residue (prev i)

def ringKey (i : Fin (2*(2*k))) := (ringEdge (row i),residue i)

def chordKey (i : Fin (2*k)) : Fin 6 × Fin k :=
  (chordEdge i,(⟨i.val/2,by omega⟩ : Fin k).rev)

def vertexKey (i : Fin (2*(2*k))) := (row i,free i)

theorem residueEq (i : Fin (2*(2*k))) : (residue i).val=
    if i.val<2*k then i.val/2 else i.val/2-k := by
  simp only [residue,diag]
  split <;> omega

theorem rowResidue (h : k%2=1) (u v : Fin (2*(2*k)))
    (a : row u=row v) (b : residue u=residue v) : u=v := by
  have z := congrArg Fin.val a
  have x := congrArg Fin.val b
  rw [residueEq,residueEq] at x
  dsimp [row] at z
  apply Fin.ext
  split_ifs at x <;> omega

theorem ring_inj (h : k%2=1) : Function.Injective (ringKey (k:=k)) := by
  intro i j eq
  have a : ∀ x y, ringEdge x=ringEdge y → x=y := by decide +kernel
  exact rowResidue h i j (a _ _ (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

theorem chord_inj : Function.Injective (chordKey (k:=k)) := by
  intro i j h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  have q := congrArg Fin.val a
  have p := congrArg Fin.val (Fin.rev_inj.mp b)
  dsimp [chordEdge] at q
  dsimp only at p
  omega

theorem vertex_inj (h : k%2=1) : Function.Injective (vertexKey (k:=k)) := by
  intro i j eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have l := congrArg Fin.val a
  dsimp [row] at l
  unfold free at b
  by_cases p : i.val%2=1
  · rw [ite_eq_left p,ite_eq_left (by omega)] at b
    exact rowResidue h i j a b
  rw [ite_eq_right p,ite_eq_right (by omega)] at b
  have e : row (prev i)=row (prev j) := by
    apply Fin.ext
    dsimp [row,prev]
    split_ifs <;> omega
  have z := congrArg Fin.val (rowResidue h _ _ e b)
  dsimp [prev] at z
  split_ifs at z <;> omega

theorem disjoint (i : Fin (2*(2*k))) (j : Fin (2*k)) : ringKey i ≠ chordKey j := by
  have t : ∀ r, ringEdge r ≠ 2 ∧ ringEdge r ≠ 3 := by decide +kernel
  have x : chordEdge j=2 ∨ chordEdge j=3 := by
    have w : (chordEdge j).val=j.val%2+2 := rfl
    omega
  intro h
  have u := (Prod.mk.inj h).1
  exact x.elim (fun e => (t _).1 (u.trans e)) (fun e => (t _).2 (u.trans e))

end Magic.Harary
