import Products.Source

namespace Products

/-- Factors are arbitrary contiguous segments of the same infinite word.
    No ordering or disjointness condition is placed on the list of intervals. -/
abbrev Cut := Nat × Nat

def segment (w : Word Four) (x n : Nat) := (List.range n).map (fun i => w (x+i))
def product (w : Word Four) (S : List Cut) :=
  (S.map fun a => segment w a.1 a.2).flatten

def read (v : List Four) (i : Nat) : Four := v[i]?.getD 0

/-- Period p of the factor starting at a of length n. -/
def Period (v : List Four) (a n p : Nat) : Prop :=
  ∀ j, j+p < n → read v (a+j) = read v (a+j+p)

theorem seglen (w : Word Four) (x n : Nat) : (segment w x n).length = n := by
  simp [segment]

theorem prodcons (w : Word Four) (x n : Nat) (S : List Cut) :
    product w ((x,n)::S) = segment w x n ++ product w S := by
  simp [product]

theorem prodlen (w : Word Four) (x n : Nat) (S : List Cut) :
    (product w ((x,n)::S)).length = n + (product w S).length := by
  rw [prodcons,List.length_append,seglen]

theorem inside (w : Word Four) (x n : Nat) (S : List Cut) {i : Nat} (hi : i < n) :
    read (product w ((x,n)::S)) i = w (x+i) := by
  rw [prodcons,read,List.getElem?_append_left (by rwa [seglen])]
  simp [segment,List.getElem?_map,List.getElem?_range hi]

theorem after (w : Word Four) (x n : Nat) (S : List Cut) {i : Nat} (hi : n ≤ i) :
    read (product w ((x,n)::S)) i = read (product w S) (i-n) := by
  rw [prodcons,read,List.getElem?_append_right (by rwa [seglen]),seglen]
  rfl

/-- A rational upper bound on every exponent in all products of exactly i factors. -/
def Admissible (w : Word Four) (i num den : Nat) : Prop :=
  ∀ (S : List Cut), S.length = i → ∀ a n p : Nat, 0 < p → p ≤ n →
    a+n ≤ (product w S).length → Period (product w S) a n p → den*n ≤ num*p

/-- Extremal-pair formulation of an attained repetition threshold.
    The upper and lower assertions include factors of every product.
    Positive lengths are required only of the lower witnesses. -/
def Exact (i num den : Nat) : Prop :=
  0 < den ∧ (∃ w, Admissible w i num den) ∧
  ∀ w, ∃ (S : List Cut) (p : Nat), S.length = i ∧ (∀ a ∈ S, 0 < a.2) ∧
    0 < p ∧ p ≤ (product w S).length ∧
    Period (product w S) 0 (product w S).length p ∧ num*p ≤ den*(product w S).length

end Products
