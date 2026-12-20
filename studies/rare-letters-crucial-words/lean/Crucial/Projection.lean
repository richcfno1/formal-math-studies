import Crucial.Words

namespace Crucial
structure Column where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Column.get (v : Column) (i : Fin 4) : Nat :=
  match i with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d

def Column.bump (v : Column) (r : Fin 4) : Bool :=
  match r with
  | 0 => 0 < v.a
  | 1 => v.a < v.b
  | 2 => v.b < v.c
  | 3 => v.c < v.d

def candidates (cap : Nat) (r : Fin 4) : List Column :=
  ((List.range cap).flatMap fun d =>
    (List.range (d+1)).flatMap fun c =>
      (List.range (c+1)).flatMap fun b =>
        (List.range (b+1)).map fun a => Column.mk a b c d).filter (·.bump r)

/-- The comparisons between two partial completion lengths. -/
structure Event where
  i : Fin 4
  j : Fin 4
  t : Nat
  s : Nat

def rows : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def events (k : Nat) : List Event :=
  rows.flatMap fun ij => (List.range k).flatMap fun u =>
    (List.range u).map fun v => Event.mk ij.1 ij.2 (u+1) (v+1)

def smaller (r : Fin 4) (x : Column) (e : Event) : Bool :=
  e.t * x.get e.i - delta e.i r < e.s * x.get e.j - delta e.j r

def larger (r : Fin 4) (x : Column) (e : Event) : Bool :=
  e.t * x.get e.i - delta e.i r > e.s * x.get e.j - delta e.j r

def pack (f : Event → Bool) : List Event → Nat
  | [] => 0
  | e :: es => (if f e then 1 else 0) + 2 * pack f es

theorem disjoint {f g : Event → Bool} (es : List Event)
    (h : ∀ e ∈ es, f e = true → g e = true → False) :
    pack f es &&& pack g es = 0 := by
  induction es with
  | nil => simp [pack]
  | cons e es ih =>
    have cur := h e (List.mem_cons_self ..)
    have tail := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit, pack, pack]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero]
      cases hf : f e <;> cases hg : g e
      · simp [Nat.mul_mod_right]
      · simp [Nat.add_mod, Nat.mul_mod_right]
      · simp [Nat.add_mod, Nat.mul_mod_right]
      · exact (cur hf hg).elim
    | succ i =>
      have reduce (b : Bool) (t : Nat) : ((if b then 1 else 0)+2*t)/2 = t := by
        cases b <;> simp <;> omega
      rw [Nat.testBit_succ, Nat.testBit_succ, reduce, reduce, ← Nat.testBit_and,
          tail, Nat.zero_testBit]

structure Entry where
  val : Column
  lt : Nat
  gt : Nat

def entry (k : Nat) (r : Fin 4) (x : Column) : Entry :=
  ⟨x,pack (smaller r x) (events k), pack (larger r x) (events k)⟩

def good (u v : Entry) : Bool := (u.lt &&& v.gt == 0) && (u.gt &&& v.lt == 0)

def table (k cap : Nat) (r : Fin 4) : List Entry :=
  (candidates cap r).map (entry k r)

variable {n : Nat} {w : Word n} {k : Nat} {L : Fin 4 → Fin n} {p : Fin 4 → Nat}

def col (w : Word n) (L : Fin 4 → Fin n) (p : Fin 4 → Nat) (r : Fin 4) : Column :=
  ⟨mult w L p 0 r, mult w L p 1 r, mult w L p 2 r, mult w L p 3 r⟩

theorem col_get (r i : Fin 4) : (col w L p r).get i = mult w L p i r := by
  match i with
  | 0 | 1 | 2 | 3 => rfl

theorem Chain.member (h : Chain w k L p) (hk : 2 ≤ k)
    (r : Fin 4) (cap : Nat) (hu : mult w L p 3 r < cap) :
    entry k r (col w L p r) ∈ table k cap r := by
  have ab := h.ordered hk 0 1 r (by decide)
  have bc := h.ordered hk 1 2 r (by decide)
  have cd := h.ordered hk 2 3 r (by decide)
  apply List.mem_map_of_mem
  rw [candidates, List.mem_filter]
  constructor
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_,hu,_,show mult w L p 2 r < mult w L p 3 r + 1 by omega,
      _,show mult w L p 1 r < mult w L p 2 r + 1 by omega,
      _,show mult w L p 0 r < mult w L p 1 r + 1 by omega,rfl⟩
  · match r with
    | 0 => exact decide_eq_true (h.diagonal hk 0)
    | 1 => exact decide_eq_true (show mult w L p 0 1 < mult w L p 1 1 by
        simp [delta] at ab; omega)
    | 2 => exact decide_eq_true (show mult w L p 1 2 < mult w L p 2 2 by
        simp [delta] at bc; omega)
    | 3 => exact decide_eq_true (show mult w L p 2 3 < mult w L p 3 3 by
        simp [delta] at cd; omega)

theorem Chain.sep (h : Chain w k L p) (l r : Fin 4) :
    pack (smaller l (col w L p l)) (events k) &&&
      pack (larger r (col w L p r)) (events k) = 0 := by
  apply disjoint
  intro e he
  simp only [events, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨⟨i,j⟩,_,u,hu,v,hv,rfl⟩ := he
  simp only [smaller, larger, col_get, decide_eq_true_eq]
  intro a b
  have gt := h.tally i l (t:=u+1) (by omega) (by omega)
  have gs := h.tally j l (t:=v+1) (by omega) (by omega)
  have ht := h.tally i r (t:=u+1) (by omega) (by omega)
  have hs := h.tally j r (t:=v+1) (by omega) (by omega)
  cases Nat.le_total ((u+1)*p i-1) ((v+1)*p j-1) with
  | inl hle => have := freq_mono w.reverse (L r) hle; omega
  | inr hle => have := freq_mono w.reverse (L l) hle; omega

theorem Chain.good (h : Chain w k L p) (l r : Fin 4) :
    Crucial.good (entry k l (col w L p l)) (entry k r (col w L p r)) = true := by
  unfold Crucial.good entry
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨h.sep l r, Nat.and_comm .. |>.trans (h.sep r l)⟩

end Crucial
