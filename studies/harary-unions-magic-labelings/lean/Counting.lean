import Permutations

namespace Magic

variable {q r t : ℕ}

theorem cancel (a : Edge 2 → Cell) (b : Edge r → Cell) (p : RunPerm q)
    (i : Fin (2*q+r)) (j : Fin 4) :
    fill a b flipEdge q (moved p r i,star j 0) +
      fill a b flipEdge q (moved p r i,star j 2) =
    fill a b flipEdge q (i,star j 0) + fill a b flipEdge q (i,star j 2) := by
  cases u : part q r i with
  | inr k => rw [move_short _ u]
  | inl z =>
    obtain ⟨k,m⟩ := z
    have H : flipEdge (star j 0)=false ∧ flipEdge (star j 2)=true := by fin_cases j <;> decide
    have l := move_long p u
    simp [fill,reorder,l,u,insertAt,put,H.1,H.2,Fin.val_rev]
    omega

theorem valid {a : Edge 2 → Cell} {b : Edge r → Cell} {y : Vertex (2*q+r) → ℕ}
    (w : SumRule (fill a b flipEdge q) y) (p : Choice q r) :
    SumRule (vary (fill a b flipEdge q) p) (shift y p) := by
  intro i j
  have h : mid (star j 0)=false ∧ mid (star j 1)=true ∧ mid (star j 2)=false := by
    fin_cases j <;> decide
  simp only [vary,shift,shuffle,h.1,h.2.1,h.2.2,ite_true,Bool.false_eq_true,ite_false]
  have t := w (p.1 i) j
  have u := cancel a b p.2 (p.1 i) j
  omega

def Pairs (t : ℕ) :=
  {x : Edge t → Fin (6*t) // Registered (fun i => (x i).val)}

theorem many {a : Edge 2 → Cell} {b : Edge r → Cell}
    {v : Vertex 2 → Cell} {w : Vertex r → Cell}
    (E : Plan a b (6*2) (6*r)) (V : Plan v w (4*2) (4*r))
    (A : Incident a v r true) (B : Incident b w r false) (q : ℕ) :
    (2*q+r).factorial*q.factorial^2 ≤ Nat.card (Pairs (2*q+r)) := by
  let x := fill a b flipEdge q
  have e := fillRank E flipEdge q
  have h (p : Choice q r) : Registered (vary x p) :=
    registered (varyRank e p) (shiftRank (fillRank V forward q) p) (valid (sumProof A B q) p)
  let f : Choice q r → Pairs (2*q+r) :=
    fun p => ⟨fun i => ⟨vary x p i,(varyRank e p).1 i⟩,h p⟩
  have l : Function.Injective f := by
    intro p z n
    apply distinct e
    funext i
    exact congrArg Fin.val (congrFun (congrArg Subtype.val n) i)
  have b : Finite (Pairs (2*q+r)) := by unfold Pairs; infer_instance
  have H := Nat.card_le_card_of_injective f l
  rw [Nat.card_eq_fintype_card (α:=Choice q r)] at H
  simpa only [Choice,RunPerm,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,
    Fintype.card_fin] using H

theorem countEven (q : ℕ) :
    (2*q).factorial*q.factorial^2 ≤ Nat.card (Pairs (2*q)) := by
  exact many (a:=evenEdge) (b:=nullEdge) (v:=evenVertex) (w:=nullVertex)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

theorem countOdd (q : ℕ) :
    (2*q+3).factorial*q.factorial^2 ≤ Nat.card (Pairs (2*q+3)) := by
  exact many (a:=longEdge) (b:=shortEdge) (v:=longVertex) (w:=shortVertex)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

end Magic
