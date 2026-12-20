import Graph

namespace Avoid

abbrev I := Fin 4

structure Lengths where
  l : I → ℕ
  ok : ∀ i, 2 ≤ l i

namespace Lengths

abbrev V (C : Lengths) := Bool ⊕ (Σ i : I, Fin (C.l i - 1))
abbrev E (C : Lengths) := Σ i : I, Fin (C.l i)

def point (C : Lengths) (i : I) (x : ℕ) : C.V :=
  if x = 0 then .inl false else if h : x-1 < C.l i - 1 then .inr ⟨i,⟨x-1,h⟩⟩ else .inl true

def code (C : Lengths) (u : C.V) : Bool ⊕ (I × ℕ) :=
  match u with
  | .inl v => .inl v
  | .inr p => .inr (p.1,p.2.val)

theorem left (C : Lengths) (i : I) : C.point i 0 = .inl false := by simp [point]

theorem right (C : Lengths) (i : I) : C.point i (C.l i) = .inl true := by
  have := C.ok i
  simp [point,show C.l i ≠ 0 by omega]

theorem position (C : Lengths) (i : I) (x : ℕ) :
    C.code (C.point i x) =
      if x = 0 then .inl false else if x < C.l i then .inr (i,x-1) else .inl true := by
  have := C.ok i
  unfold point
  split_ifs <;> first | rfl | omega

variable {C : Lengths} {i j : I} {x y : ℕ}

theorem point_eq (hx : x ≤ C.l i) (hy : y ≤ C.l j) (he : C.point i x = C.point j y) :
    (i=j ∧ x=y) ∨ (x=0 ∧ y=0) ∨ (x=C.l i ∧ y=C.l j) := by
  have e := congrArg C.code he
  rw [position,position] at e
  split_ifs at e <;> simp only [Sum.inr.injEq,Prod.mk.injEq,Sum.inl.injEq] at e <;> grind

theorem point_ne (hx : x < C.l i) : C.point i x ≠ C.point i (x+1) := by
  intro eq
  have := point_eq hx.le hx eq
  omega

def edge (C : Lengths) (e : C.E) := (C.point e.1 e.2.val, C.point e.1 (e.2.val+1))

theorem simple_edges (C : Lengths) (e d : C.E) (h : Same (C.edge e) (C.edge d)) : e=d := by
  rcases e with ⟨i,x,hx⟩
  rcases d with ⟨j,y,hy⟩
  change Same (C.point i x,C.point i (x+1)) (C.point j y,C.point j (y+1)) at h
  have pi := C.ok i
  have pj := C.ok j
  suffices i=j ∧ x=y by obtain ⟨rfl,rfl⟩ := this; rfl
  rcases (ordered _ _ _ _).mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have a := point_eq hx.le hy.le h1
    have b := point_eq hx hy h2
    grind
  · have a := point_eq hx.le hy h1
    have b := point_eq hx hy.le h2
    grind

theorem all_points (C : Lengths) (v : C.V) : ∃ i x, x ≤ C.l i ∧ v = C.point i x := by
  rcases v with (_|_)|⟨i,x,hx⟩
  · exact ⟨0,0,by omega,(C.left _).symm⟩
  · exact ⟨0,C.l 0,le_rfl,(C.right _).symm⟩
  · refine ⟨i,x+1,by omega,?_⟩
    simp [point,hx]

def graph (C : Lengths) : Graph C.V C.E where
  edge := C.edge
  distinct := fun e => point_ne e.2.isLt
  simple := C.simple_edges
  incident := by
    intro v
    obtain ⟨i,x,hx,rfl⟩ := C.all_points v
    by_cases lt : x < C.l i
    · exact ⟨⟨i,x,lt⟩,Or.inl rfl⟩
    have hi := C.ok i
    refine ⟨⟨i,x-1,by omega⟩,Or.inr ?_⟩
    change C.point i x = C.point i (x-1+1)
    rw [show x-1+1=x by omega]

theorem step (hx : x < C.l i) : C.graph.Adj (C.point i x) (C.point i (x+1)) :=
  ⟨⟨i,x,hx⟩,Or.inl rfl⟩

theorem line {k : I} {t : ℕ} (ht : t < C.l k) (hx : x ≤ C.l i) (hy : y ≤ C.l j)
    (a : C.point i x = C.point k t) (b : C.point j y = C.point k (t+1)) :
    x+y ≤ 1 ∨ C.l i+C.l j ≤ x+y+1 ∨ (i=j ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  have e := point_eq hx ht.le a
  have f := point_eq hy ht b
  have := C.ok k
  grind

theorem near (hx : x ≤ C.l i) (hy : y ≤ C.l j)
    (h : C.point i x = C.point j y ∨ C.graph.Adj (C.point i x) (C.point j y)) :
    x+y ≤ 1 ∨ C.l i+C.l j ≤ x+y+1 ∨ (i=j ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  rcases h with eq|⟨⟨k,t,ht⟩,he⟩
  · have := point_eq hx hy eq
    grind
  · change Same (C.point i x,C.point j y) (C.point k t,C.point k (t+1)) at he
    rcases (ordered _ _ _ _).mp he with ⟨p,q⟩|⟨p,q⟩
    · exact line ht hx hy p q
    · have := line ht hy hx q p
      grind

def size (C : Lengths) := C.l 0 + C.l 1 + C.l 2 + C.l 3

theorem edges (C : Lengths) : Fintype.card C.E = C.size := by
  simp [E,I,size,Fintype.card_sigma,Fin.sum_univ_four]

theorem order (C : Lengths) : Fintype.card C.V + 2 = C.size := by
  have a := C.ok 0
  have b := C.ok 1
  have c := C.ok 2
  have d := C.ok 3
  simp only [V,Fintype.card_sum,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin,
    Fin.sum_univ_four,size]
  omega

end Lengths
end Avoid
