import Products.Words

namespace Products

/-- Two positive length pieces witnessing an exponent at least 5/2. -/
def Base (w : Word Four) : Prop :=
  ∃ x y l r p : Nat, 0 < p ∧ p ≤ l ∧ 0 < r ∧ 5*p ≤ 2*(l+r) ∧
    Period (product w [(x,l),(y,r)]) 0 (l+r) p

namespace Prune

def sourceIndex (x y l i : Nat) := if i < l then x+i else y+(i-l)

def pass (x y l r p : Nat) (v : List Four) : Bool :=
  decide (0 < p ∧ p ≤ l ∧ 0 < r ∧ 5*p ≤ 2*(l+r) ∧ x+l ≤ v.length ∧ y+r ≤ v.length) &&
    (List.range (l+r-p)).all fun i =>
      read v (sourceIndex x y l i) == read v (sourceIndex x y l (i+p))

def Extends (w : Word Four) (v : List Four) := ∀ i < v.length, w i = read v i

private theorem here {w : Word Four} {v : List Four} {x y l r p : Nat}
    (hv : Extends w v) (ok : pass x y l r p v = true) : Base w := by
  obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,hl,hr,he,hx,hy⟩ := of_decide_eq_true h
  refine ⟨x,y,l,r,p,hp,hl,hr,he,?_⟩
  have raw (j : Nat) (hj : j < l+r) :
      read (product w [(x,l),(y,r)]) j = read v (sourceIndex x y l j) := by
    unfold sourceIndex
    split
    · rw [inside w x l _ (by omega : j < l),hv (x+j) (by omega)]
    · rw [after w x l _ (by omega : l ≤ j),inside w y r _ (by omega : j-l < r),
        hv (y+(j-l)) (by omega)]
  intro i hi
  rw [Nat.zero_add,raw i (by omega),raw (i+p) hi]
  exact eq_of_beq (List.all_eq_true.mp all i (List.mem_range.mpr (by omega)))

inductive Tree where
  | stop : Nat → Nat → Nat → Nat → Nat → Tree
  | more : Tree → Tree → Tree → Tree → Tree

def Tree.check : Tree → List Four → Bool
  | .stop x y l r p,v => pass x y l r p v
  | .more A B C D,v => A.check (v++[0]) && B.check (v++[1]) &&
    C.check (v++[2]) && D.check (v++[3])

private theorem extend {w : Word Four} {v : List Four} (hv : Extends w v)
    {c : Four} (hc : w v.length = c) : Extends w (v++[c]) := by
  intro i hi
  unfold read
  by_cases h : i < v.length
  · rw [List.getElem?_append_left h]
    exact hv i h
  · rw [List.length_append,List.length_singleton] at hi
    rw [show i=v.length by omega,List.getElem?_concat_length]
    exact hc

theorem sound (T : Tree) {w : Word Four} {v : List Four}
    (hv : Extends w v) (ok : T.check v = true) : Base w := by
  induction T generalizing v with
  | stop => exact here hv ok
  | more A B C D hA hB hC hD =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    have options : ∀ z : Four, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases options (w v.length) with h|h|h|h
    · exact hA (extend hv h) ok.1.1.1
    · exact hB (extend hv h) ok.1.1.2
    · exact hC (extend hv h) ok.1.2
    · exact hD (extend hv h) ok.2

end Prune
end Products
