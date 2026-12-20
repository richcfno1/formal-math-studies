import Base

namespace GraphBell
noncomputable section
variable {n k : ℕ}

abbrev Slot (f : Leader n k) := {i : Fin n // i.val < k ∧ f.val i = i}

def first (f : Leader n k) : Option (Slot f) → Fin (n + 1)
  | none => 0
  | some i => i.val.succ

def put (f : Leader n k) (o : Option (Slot f)) : Leader (n+1) k :=
  ⟨Fin.cases (first f o) (fun i => (f.val i).succ), by
    intro i
    cases i using Fin.cases with
    | zero =>
      cases o with
      | none => simp [first]
      | some j =>
        have h := j.property.1
        simp [first,j.property.2,h]
    | succ i =>
      obtain ⟨hl,hu,he⟩ := f.property i
      simp [hl,he]
      omega⟩

@[simp] theorem putSucc (f : Leader n k) (o : Option (Slot f)) (i : Fin n) :
    (put f o).val i.succ = (f.val i).succ := by simp [put]

@[simp] theorem putZero (f : Leader n k) (o : Option (Slot f)) :
    (put f o).val 0 = first f o := by simp [put]

theorem nonzero (g : Leader (n+1) k) (i : Fin n) : g.val i.succ ≠ 0 := by
  have h := (g.property i.succ).1
  exact ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) h)

def prev (g : Leader (n+1) k) (i : Fin n) :=
  (g.val i.succ).pred (nonzero g i)

@[simp] theorem prevEq (g : Leader (n+1) k) (i : Fin n) :
    (prev g i).succ = g.val i.succ := Fin.succ_pred _ _

def omitFirst (g : Leader (n+1) k) : Leader n k :=
  ⟨prev g, fun i => by
    obtain ⟨hl,hu,he⟩ := g.property i.succ
    rw [← prevEq] at hl hu
    simp only [Fin.succ_le_succ_iff,Fin.val_succ] at hl hu
    refine ⟨by omega,by omega,Fin.succ_injective n ?_⟩
    rw [prevEq,prevEq,he]⟩

@[simp] theorem omitPut (f : Leader n k) (o : Option (Slot f)) :
    omitFirst (put f o) = f := by
  apply Subtype.ext
  funext i
  apply Fin.succ_injective
  exact (prevEq _ i).trans (putSucc _ _ i)

def takeFirst (g : Leader (n+1) k) : Option (Slot (omitFirst g)) :=
  if h : g.val 0 = 0 then none else
    some ⟨(g.val 0).pred h, by
      have hu := (g.property 0).2.1
      have hs := Fin.succ_pred _ h
      rw [←hs] at hu
      simp only [Fin.val_zero, Fin.val_succ] at hu
      refine ⟨by omega,Fin.succ_injective n ?_⟩
      change (prev g _).succ = _
      rw [prevEq,hs,(g.property 0).2.2]⟩

theorem recover (g : Leader (n+1) k) : put (omitFirst g) (takeFirst g) = g := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [putZero]
    unfold takeFirst
    split
    · exact Eq.symm (by assumption)
    · exact Fin.succ_pred _ (by assumption)
  | succ i => exact (putSucc _ _ i).trans (prevEq _ _)

theorem firstInj (f : Leader n k) : Function.Injective (first f) := by
  intro a b h
  cases a <;> cases b <;> simp [first] at h ⊢
  · exact False.elim (Fin.succ_ne_zero _ h.symm)
  · exact Subtype.ext h

def extend (n k : ℕ) (x : Σ f : Leader n k, Option (Slot f)) := put x.1 x.2

theorem oneToOne (n k : ℕ) : Function.Injective (extend n k) := by
  rintro ⟨f,a⟩ ⟨g,b⟩ h
  change put f a = put g b at h
  have e := congrArg omitFirst h
  rw [omitPut,omitPut] at e
  subst g
  have e' := congrArg (fun y : Leader (n+1) k => y.val 0) h
  rw [putZero,putZero] at e'
  rw [firstInj f e']

def addVertex (n k : ℕ) : (Σ f : Leader n k, Option (Slot f)) ≃ Leader (n+1) k :=
  Equiv.ofBijective (extend n k)
    ⟨oneToOne n k,fun g => ⟨⟨omitFirst g,takeFirst g⟩,recover g⟩⟩

end
end GraphBell
