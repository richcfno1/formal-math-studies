import Plan

namespace Magic

variable {q r d : ℕ}

def part (q r : ℕ) : Fin (2*q+r) ≃ (Fin 2 × Fin q) ⊕ Fin r :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))

def put (rev : Fin d → Bool) (q : ℕ) (j : Fin d) (i : Fin q) : Fin q :=
  if rev j then i.rev else i

theorem put_injective (rev : Fin d → Bool) (j : Fin d) :
    Function.Injective (put rev q j) := by
  intro i k h
  unfold put at h
  split at h
  · exact Fin.rev_inj.mp h
  exact h

def reorder (rev : Fin d → Bool) (q r : ℕ) (x : Fin (2*q+r) × Fin d) :
    (((Fin 2 × Fin d) × Fin q) ⊕ (Fin r × Fin d)) :=
  match part q r x.1 with
  | .inl (k,i) => .inl ((k,x.2),put rev q x.2 i)
  | .inr s => .inr (s,x.2)

theorem reorder_injective (rev : Fin d → Bool) :
    Function.Injective (reorder rev q r) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [reorder]
  cases x : part q r i with
  | inl p =>
    obtain ⟨k,m⟩ := p
    cases y : part q r j with
    | inl z =>
      obtain ⟨l,n⟩ := z
      simp only [Sum.inl.injEq,Prod.mk.injEq]
      rintro ⟨⟨rfl,rfl⟩,h⟩
      have a := put_injective _ _ h
      subst n
      exact ⟨(part q r).injective (x.trans y.symm),rfl⟩
    | inr l => simp
  | inr p =>
    cases y : part q r j with
    | inl l => obtain ⟨k,m⟩ := l; simp
    | inr z =>
      simp only [Sum.inr.injEq,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact ⟨(part q r).injective (x.trans y.symm),rfl⟩

def fill (a : Fin 2 × Fin d → Cell) (b : Fin r × Fin d → Cell) (rev : Fin d → Bool)
    (q : ℕ) := insertAt a b q ∘ reorder rev q r

theorem fillRank {a : Fin 2 × Fin d → Cell} {b : Fin r × Fin d → Cell}
    (h : Plan a b (d*2) (d*r)) (rev : Fin d → Bool) (q : ℕ) :
    Rank (d*(2*q+r)) (fill a b rev q) := by
  rw [show d*(2*q+r)=d*2*q+d*r by ring]
  have l := planRank h q
  exact ⟨fun _ => l.1 _,l.2.comp (reorder_injective rev)⟩

def flipEdge (j : Fin 6) := decide (4 ≤ j.val)

def forward (_ : Fin 4) := false

def Balance (p z l c : Cell) (r : ℕ) (long : Bool) :=
  p.1+z.1+l.1+long.toNat=14+c.1 ∧ p.2+z.2+l.2+(!long).toNat=7*r+c.2

def Incident {n : ℕ} (a : Edge n → Cell) (v : Vertex n → Cell) (r : ℕ) (long : Bool) :=
  ∀ i j, Balance (a (i,star j 0)) (a (i,star j 1)) (a (i,star j 2)) (v (i,j)) r long

instance {n : ℕ} (a : Edge n → Cell) (v : Vertex n → Cell) (r : ℕ) (long : Bool) :
    Decidable (Incident a v r long) := by unfold Incident Balance; infer_instance

theorem scaled {p z l c : Cell} (h : Balance p z l c r true) (i : Fin q) :
    (base p q+i.val)+(base z q+i.val)+(base l q+i.rev.val)+1 =
      7*(2*q+r)+(base c q+i.val) := by
  obtain ⟨h,t⟩ := h
  change p.1+z.1+l.1+1=14+c.1 at h
  change p.2+z.2+l.2+0=7*r+c.2 at t
  have s : i.val+i.rev.val+1=q := by rw [Fin.val_rev]; omega
  unfold base
  linear_combination q*h + t + s

theorem fixed {p z l c : Cell} (h : Balance p z l c r false) (q : ℕ) :
    base p q + base z q + base l q + 1 = 7*(2*q+r) + base c q := by
  obtain ⟨h,t⟩ := h
  change p.1+z.1+l.1+0=14+c.1 at h
  change p.2+z.2+l.2+1=7*r+c.2 at t
  unfold base
  linear_combination q*h + t

theorem sumProof {a : Edge 2 → Cell} {b : Edge r → Cell}
    {v : Vertex 2 → Cell} {w : Vertex r → Cell}
    (A : Incident a v r true) (B : Incident b w r false) (q : ℕ) :
    SumRule (fill a b flipEdge q) (fill v w forward q) := by
  intro i j
  have h : flipEdge (star j 0)=false ∧ flipEdge (star j 1)=false ∧
      flipEdge (star j 2)=true := by fin_cases j <;> decide
  unfold fill
  simp only [Function.comp_apply,reorder]
  cases u : part q r i with
  | inl l =>
    obtain ⟨k,m⟩ := l
    simp only [insertAt,put,h.1,h.2.1,h.2.2,forward,ite_true,Bool.false_eq_true,ite_false]
    exact scaled (A k j) m
  | inr k =>
    exact fixed (B k j) q

theorem generate {a : Edge 2 → Cell} {b : Edge r → Cell}
    {v : Vertex 2 → Cell} {w : Vertex r → Cell}
    (E : Plan a b (6*2) (6*r)) (V : Plan v w (4*2) (4*r))
    (A : Incident a v r true) (B : Incident b w r false) (q : ℕ) :
    ESuper (2*q+r) (17*(2*q+r)+2) ∧ VSuper (2*q+r) (23*(2*q+r)+2) :=
  labels (fillRank E flipEdge q) (fillRank V forward q) (sumProof A B q)

end Magic
