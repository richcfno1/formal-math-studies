import Example

namespace IdealWidth

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quad (x : Four) : Quad := (x 0,x 1,x 2,x 3)

def vec (a : Quad) (i : Fin 4) :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2.1 else a.2.2.2

theorem quad_vec (a : Quad) : quad (vec a) = a := rfl

theorem vec_quad (x : Four) : vec (quad x) = x := by
  funext i
  fin_cases i <;> rfl

theorem vec_le {a b : Quad} (h : a ≤ b) : vec a ≤ vec b := by
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

def valid (z : Quad) := decide (
  z.2.1 ≤ z.1+2 ∧ z.2.2.2 ≤ z.1+3 ∧ z.2.2.1 ≤ z.2.1+2 ∧
    z.2.2.2 ≤ z.2.1+3 ∧ z.2.2.2 ≤ z.2.2.1+2)

def words : List Quad := ((List.range 3).product ((List.range 4).product
    ((List.range 4).product (List.range 6)))).filter valid

theorem word_iff (z : Quad) : z ∈ words ↔ law (vec z) := by
  obtain ⟨a,b,c,d⟩ := z
  simp [words,valid,law,vec]
  omega

/-- A candidate chain cover of the 167 valid tuples. -/
def chains : List (List Quad) := [
  [(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,1,2),(0,0,1,3),(0,0,2,3),(0,1,2,3),(1,3,2,3)],
  [(0,0,1,0),(0,0,1,1),(0,0,2,1),(0,0,2,2),(0,1,2,2),(0,1,3,2),(0,1,3,3),(0,2,3,3),(2,2,3,5)],
  [(0,1,0,0),(0,1,0,1),(0,1,0,2),(0,1,1,2),(0,1,1,3),(1,1,1,3),(1,1,2,3),(1,1,3,3),(2,1,3,3)],
  [(1,0,0,0),(1,0,0,1),(1,0,0,2),(1,0,1,2),(1,0,1,3),(2,0,1,3),(2,1,1,3),(2,2,1,3),(2,2,2,4)],
  [(0,0,2,0),(0,1,2,0),(0,1,3,0),(0,2,3,0),(1,2,3,0),(1,3,3,0),(1,3,3,2)],
  [(0,1,1,0),(0,1,1,1),(0,1,2,1),(0,1,3,1),(0,2,3,1),(0,2,3,2),(1,2,3,3)],
  [(0,2,0,0),(0,2,0,1),(0,2,0,2),(1,2,0,2),(1,3,0,2),(1,3,1,2),(2,3,1,2),(2,3,1,3)],
  [(1,0,1,0),(1,0,1,1),(1,0,2,1),(1,0,2,2),(1,0,2,3),(1,1,2,4),(1,1,3,4),(2,1,3,4)],
  [(1,1,0,0),(1,1,0,1),(1,1,0,2),(1,1,1,2),(1,1,2,2),(1,1,3,2),(1,2,3,2),(1,3,3,3)],
  [(2,0,0,0),(2,0,0,1),(2,0,0,2),(2,0,1,2),(2,1,1,2),(2,2,1,2),(2,2,2,2),(2,2,3,2)],
  [(0,2,1,0),(0,2,1,1),(0,2,1,2),(0,2,1,3),(1,2,1,3),(1,3,1,3),(1,3,3,4)],
  [(1,0,2,0),(1,1,2,0),(1,1,3,0),(2,1,3,0),(2,1,3,1),(2,2,3,1),(2,3,3,1)],
  [(1,1,1,0),(1,1,1,1),(1,1,2,1),(1,1,3,1),(1,2,3,1),(1,3,3,1),(2,3,3,5)],
  [(1,2,0,0),(1,2,0,1),(1,2,1,1),(1,2,1,2),(1,2,2,2),(1,2,2,4),(1,2,3,4)],
  [(2,0,1,0),(2,0,1,1),(2,0,2,1),(2,0,2,2),(2,0,2,3),(2,1,2,3),(2,1,2,4)],
  [(2,1,0,0),(2,1,0,1),(2,1,0,2),(2,2,0,2),(2,2,2,3)],
  [(0,2,2,0),(0,2,2,1),(0,2,2,2),(0,2,2,3),(1,2,2,3),(1,3,2,4)],
  [(1,2,1,0),(1,2,2,0),(1,2,2,1),(1,3,2,2),(2,3,3,3)],
  [(1,3,0,0),(1,3,0,1),(1,3,1,1),(2,3,1,1),(2,3,2,2)],
  [(2,0,2,0),(2,1,2,0),(2,1,2,1),(2,1,2,2),(2,1,3,2),(2,3,3,4)],
  [(2,1,1,0),(2,1,1,1),(2,2,1,1),(2,2,2,1),(2,2,3,3)],
  [(2,2,0,0),(2,2,0,1),(2,3,0,1),(2,3,0,2),(2,3,2,3)],
  [(1,3,1,0),(1,3,2,0),(1,3,2,1),(2,3,2,1),(2,3,2,4)],
  [(2,2,1,0),(2,2,2,0),(2,2,3,0),(2,2,3,4)],
  [(2,3,0,0),(2,3,1,0),(2,3,2,0),(2,3,3,0),(2,3,3,2)]]

def rankFive := words.filter fun z => z.1 + z.2.1 + z.2.2.1 + z.2.2.2 == 5

theorem five_iff (z : Quad) : z ∈ rankFive ↔ law (vec z) ∧ wt (vec z) = 5 := by
  rw [rankFive,List.mem_filter,word_iff]
  simp [wt,Fin.sum_univ_succ,vec]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem sizes : words.length = 167 ∧ words.Nodup ∧
    rankFive.length = 25 ∧ rankFive.Nodup := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem covered : (words.all fun z => chains.flatten.contains z) = true := by decide +kernel

set_option maxRecDepth 12000 in
theorem ordered : ∀ L ∈ chains, L.Pairwise (· ≤ ·) := by decide +kernel

end IdealWidth
