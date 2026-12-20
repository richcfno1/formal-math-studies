import USP.Core
import USP.Certificate

namespace SUSP
open Family Mark Column
open Cert (word table code)

def rowList (n : ℕ) : List (Row (Fin n)) :=
  (List.finRange n).map (Prod.mk X) ++ (List.finRange n).map (Prod.mk Y) ++
  (List.finRange n).map (Prod.mk Z)

def fixedCols {I : Type} (j : I) : List (Column I) :=
  [sp j true, sp j false, sq j true, sq j false, one (X,j), one (Y,j), one (Z,j)]

def baseCols (I : Type) : List (Column I) :=
  [unif .xyz, unif .yzx, unif .zxy, unif .xzy, unif .zyx, unif .yxz]

def colList (n : ℕ) : List (Column (Fin n)) :=
  baseCols _ ++ (List.finRange n).flatMap fixedCols ++
  (List.finRange n).flatMap fun j => (List.finRange n).map (pair j)

theorem rowList_all (n : ℕ) (i : Row (Fin n)) : i ∈ rowList n := by
  obtain ⟨f,i⟩ := i
  cases f <;> simp [rowList]

theorem rowList_nodup (n : ℕ) : (rowList n).Nodup := by
  have sep (f : Family) : ((List.finRange n).map (Prod.mk f)).Nodup :=
    (List.nodup_finRange n).map (fun _ _ he => congrArg Prod.snd he)
  simp only [rowList, List.nodup_append, sep, true_and]
  simp
  grind

theorem colList_all (n : ℕ) (i : Column (Fin n)) : i ∈ colList n := by
  cases i with
  | unif p => cases p <;> simp [colList,baseCols]
  | sp j b => cases b <;> simp [colList,fixedCols]
  | sq j b => cases b <;> simp [colList,fixedCols]
  | one w => obtain ⟨f,j⟩ := w; cases f <;> simp [colList,fixedCols]
  | pair j k => simp [colList]

theorem colList_len (n : ℕ) : (colList n).length = 6 + n * 7 + n * n := by
  have h (l : List (Fin n)) : (l.flatMap fixedCols).length = l.length * 7 := by
    induction l with
    | nil => simp
    | cons i t ih => simp [fixedCols] at *; omega
  have g (l : List (Fin n)) :
      (l.flatMap fun j => (List.finRange n).map (pair j)).length = l.length * n := by
    induction l with
    | nil => simp
    | cons i t ih => simp [Nat.add_mul,ih]; omega
  simp only [colList,List.length_append,h,g,List.length_finRange]
  rfl

def headPart (f : Family) : List ℕ :=
  [code f, code (Perm.yzx.run f), code (Perm.zxy.run f), code (Perm.xzy.run f),
    code (Perm.zyx.run f), code (Perm.yxz.run f)]

def fixedPart (n : ℕ) (f : Family) (i j : ℕ) : List ℕ :=
  [code (slot f (shift P Q j j true (f,i))), code (slot f (shift P Q j j false (f,i))),
   code (slot f (shift Q P j ((j+1)%n) true (f,i))),
   code (slot f (shift Q P j ((j+1)%n) false (f,i))),
   code (slot f (fill (fun w => decide (w = (X,j))) (f,i))),
   code (slot f (fill (fun w => decide (w = (Y,j))) (f,i))),
   code (slot f (fill (fun w => decide (w = (Z,j))) (f,i)))]

def pairLetter (f : Family) (i j k : ℕ) (test : Bool) : ℕ :=
  match f with
  | X => if i = j then 0 else if test then 1 else 2
  | Y => if i = k then 1 else 0
  | Z => if test then 2 else if i = j ∨ i = k then 0 else 1

def writeRow (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) (f : Family) (i : ℕ) : List ℕ :=
  headPart f ++ (List.range n).flatMap (fixedPart n f i) ++
    (List.range n).flatMap fun j => (List.range n).map fun k => pairLetter f i j k (E j k i)

def writeTable (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) : Cert.Table :=
  (List.range n).map (writeRow n E X) ++ (List.range n).map (writeRow n E Y) ++
  (List.range n).map (writeRow n E Z)

variable {n : ℕ} {E : ℕ → ℕ → ℕ → Bool}

def graph (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) : Edges (Fin n) :=
  fun i j k => E i j k = true
instance (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) (i j k : Fin n) : Decidable (graph n E i j k) :=
  inferInstanceAs (Decidable (E i j k = true))

abbrev digits (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) :=
  color (finRotate n) (graph n E)

theorem base_part (f : Family) (i : Fin n) :
    word (digits n E) (baseCols _) (f,i) = headPart f := rfl

theorem fixed_part (f : Family) (i j : Fin n) :
    word (digits n E) (fixedCols j) (f,i) = fixedPart n f i j := by
  have : NeZero n := i.neZero
  have he : (j + 1).val = (j.val+1)%n := by
    simp [Fin.val_add, Nat.add_mod_mod]
  cases f <;> simp [digits,word,fixedCols,color,shift,fill,fixedPart,← Fin.val_inj,he]

theorem pair_part (f : Family) (i j k : Fin n) :
    code (digits n E (f,i) (pair j k)) = pairLetter f i j k (E j k i) := by
  cases f <;> simp [digits,pairLetter,color,fill,pick,graph,← Fin.val_inj] <;>
    split_ifs <;> simp [slot,Cert.code] <;> grind

theorem list_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem word_rule (f : Family) (i : Fin n) :
    word (digits n E) (colList n) (f,i) = writeRow n E f i.val := by
  unfold word colList writeRow
  rw [← list_vals]
  simp only [List.map_append, List.map_flatMap, List.map_map, List.flatMap_map,
    Function.comp_def]
  have hb := base_part (E := E) f i
  have hf := fixed_part (E := E) f i
  unfold word at hb hf
  simp only [hb, hf, pair_part]

theorem write_spec (n : ℕ) (E : ℕ → ℕ → ℕ → Bool) :
    writeTable n E = table (digits n E) (rowList n) (colList n) := by
  unfold writeTable table rowList
  rw [← list_vals]
  simp only [List.map_append, List.map_map, Function.comp_def, word_rule]

end SUSP
