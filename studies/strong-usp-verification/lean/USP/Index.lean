import USP.Input
import USP.Linearize

/-!
Numerical indexing of the six-vertex construction. The executable
predicate scans the padded input list and computes the two private
indices of an edge by forward arithmetic. It never needs an inverse
encoding on arbitrary natural numbers.
-/

namespace SUSP

def dim (size : ℕ) := let t := size+1; t + t*(t*t)*2

def decode (size : ℕ) : Fin (dim size) ≃ Gadget (Fin (size+1)) :=
  let t := size+1
  let pack : (Fin t × Fin t × Fin t) ≃ Fin (t*(t*t)) :=
    ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv
  let extra := (pack.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  (((Equiv.refl _).sumCongr extra).trans finSumFinEquiv).symm

def rawEdge (size : ℕ) (ts : List Triple) (i j k : ℕ) : Bool :=
  (decide (size < i) && i == j && j == k) ||
  ((ts.all fun a => decide (a.1 < size) && decide (a.2.1 < size) &&
      decide (a.2.2 < size)) &&
    (((size,size,size) :: ts).any fun a =>
      let t := size+1
      let p := t + 2 * (a.2.2 + t * a.2.1 + t * t * a.1)
      (i == a.1 && j == p && k == p + 1) ||
      (i == p + 1 && j == a.2.1 && k == p) ||
      (i == p && j == p + 1 && k == a.2.2)))

private def baseIndex (size : ℕ) (a : Triple) :=
  let t := size+1
  t + 2 * (a.2.2 + t * a.2.1 + t*t * a.1)

private def OnNumbers (size : ℕ) (a : Triple) (i j k : ℕ) : Prop :=
  let p := baseIndex size a
  (i = a.1 ∧ j = p ∧ k = p + 1) ∨
  (i = p + 1 ∧ j = a.2.1 ∧ k = p) ∨
  (i = p ∧ j = p + 1 ∧ k = a.2.2)

theorem rawEdge_iff (size : ℕ) (ts : List Triple) (i j k : ℕ) :
    rawEdge size ts i j k = true ↔
      (size < i ∧ i = j ∧ j = k) ∨
      (ValidInput size ts ∧ ∃ a ∈ (size,size,size) :: ts, OnNumbers size a i j k) := by
  simp only [rawEdge, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq, and_assoc, or_assoc, ValidInput, OnNumbers, baseIndex]

variable {I : Type}

private def OnGadget (a b c : I) (x y z : Gadget I) : Prop :=
  let p : Gadget I := .inr ((a,b,c),false)
  let q : Gadget I := .inr ((a,b,c),true)
  (x = .inl a ∧ y = p ∧ z = q) ∨
  (x = q ∧ y = .inl b ∧ z = p) ∨
  (x = p ∧ y = q ∧ z = .inl c)

theorem edgeShape (E : Edges I) (x y z : Gadget I) :
    linearize E x y z ↔
      ((∃ v, x = .inr v) ∧ x = y ∧ y = z) ∨
      ∃ a b c, E a b c ∧ OnGadget a b c x y z := by
  constructor
  · intro h
    rcases x with a | ⟨⟨i,j,k⟩,p⟩ <;>
      rcases y with b | ⟨⟨l,m,n⟩,q⟩ <;>
      rcases z with c | ⟨⟨u,v,w⟩,r⟩ <;> simp [linearize] at h
    · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
      exact .inr ⟨_,_,_,h,.inl ⟨rfl,rfl,rfl⟩⟩
    · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
      exact .inr ⟨_,_,_,h,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
      exact .inr ⟨_,_,_,h,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
    · rcases h with ⟨⟨⟨rfl,rfl,rfl⟩,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
      exact .inl ⟨⟨_,rfl⟩,rfl,rfl⟩
  · rintro (⟨⟨v,rfl⟩,rfl,rfl⟩ | ⟨a,b,c,h,ho⟩)
    · exact ⟨rfl,rfl⟩
    rcases ho with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      exact ⟨rfl,rfl,rfl,h⟩

variable {size : ℕ}

theorem decode_old (i : Fin (dim size)) (a : Fin (size+1)) :
    decode size i = .inl a ↔ i.val = a.val := by
  rw [← Equiv.eq_symm_apply, ← Fin.val_inj]
  rfl

theorem decode_false (i : Fin (dim size)) (a b c : Fin (size+1)) :
    decode size i = .inr ((a,b,c),false) ↔
    i.val = baseIndex size (a.val,b.val,c.val) := by
  rw [← Equiv.eq_symm_apply, ← Fin.val_inj]
  change (i.val = size+1 + (0 + 2 * _)) ↔ _
  rw [Nat.zero_add]
  rfl

theorem decode_true (i : Fin (dim size)) (a b c : Fin (size+1)) :
    decode size i = .inr ((a,b,c),true) ↔
    i.val = baseIndex size (a.val,b.val,c.val) + 1 := by
  rw [← Equiv.eq_symm_apply, ← Fin.val_inj]
  change (i.val = size+1 + (1 + 2 * _)) ↔ _
  rw [Nat.add_comm 1 (_ * _), ← Nat.add_assoc]
  rfl

theorem decode_fresh (i : Fin (dim size)) :
    (∃ v, decode size i = .inr v) ↔ size < i.val := by
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,t⟩,h⟩
    cases t
    · rw [(decode_false i a b c).mp h]
      exact Nat.lt_add_right _ (Nat.lt_succ_self size)
    · rw [(decode_true i a b c).mp h]
      exact Nat.lt_add_right _ (Nat.lt_add_right _ (Nat.lt_succ_self size))
  · intro h
    cases e : decode size i with
    | inl a =>
      rw [(decode_old i a).mp e] at h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ a.isLt) h)
    | inr v => exact ⟨v,rfl⟩

theorem onGadget_iff (a b c : Fin (size+1)) (i j k : Fin (dim size)) :
    OnGadget a b c (decode size i) (decode size j) (decode size k) ↔
      OnNumbers size (a.val,b.val,c.val) i.val j.val k.val := by
  simp only [OnGadget, OnNumbers, decode_old, decode_false, decode_true]

theorem rawEdge_spec (size : ℕ) (ts : List Triple) (i j k : Fin (dim size)) :
    rawEdge size ts i.val j.val k.val = true ↔
      linearize (inputEdges size ts) (decode size i) (decode size j) (decode size k) := by
  rw [rawEdge_iff, edgeShape]
  simp only [decode_fresh, (decode size).apply_eq_iff_eq, Fin.val_inj, onGadget_iff]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨hv,⟨a,b,c⟩,ht,ho⟩
    have hlt : a < size+1 ∧ b < size+1 ∧ c < size+1 := by
      rcases List.mem_cons.mp ht with heq | hm
      · simp only [Prod.mk.injEq] at heq
        omega
      · obtain ⟨ha,hb,hc⟩ := hv _ hm
        exact ⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, Nat.lt_succ_of_lt hc⟩
    exact ⟨⟨a,hlt.1⟩,⟨b,hlt.2.1⟩,⟨c,hlt.2.2⟩,⟨hv,ht⟩,ho⟩
  · rintro ⟨a,b,c,⟨hv,ht⟩,ho⟩
    exact ⟨hv,(a.val,b.val,c.val),ht,ho⟩

end SUSP
