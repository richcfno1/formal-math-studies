import Chain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace Twins
open Finset
variable {u : ℕ → Bool} {r i p : ℕ}

/-- Sentinel endpoints turn omissions at either end into ordinary gaps. -/
def ext (a : ℕ → ℕ) (k r i : ℕ) :=
  if i=0 then 0 else if i≤k then a (i-1)+3 else r+6

def Chain.A (c : Chain u r) := ext c.x c.k r
def Chain.B (c : Chain u r) := ext c.y c.k r
def Chain.T (c : Chain u r) (i : ℕ) := c.A i + c.B i

theorem Chain.real (c : Chain u r) (g : i<c.k) :
    c.A (i+1) = c.x i+3 ∧ c.B (i+1) = c.y i+3 ∧ c.T (i+1)=c.S i+6 := by
  simp [Chain.A,Chain.B,Chain.S,Chain.T,ext,show i+1≤c.k from g]
  omega

theorem Chain.start (c : Chain u r) : c.A 0=0 ∧ c.B 0=0 ∧ c.T 0=0 := by
  simp [Chain.A,Chain.B,Chain.T,ext]

theorem Chain.last (c : Chain u r) : c.A (c.k+1)=r+6 ∧ c.B (c.k+1)=r+6 ∧
    c.T (c.k+1)=2*r+12 := by
  simp [Chain.A,Chain.B,Chain.T,ext]
  omega

theorem Chain.progress (c : Chain u r) (g : i≤c.k) :
    c.A i ≤ c.A (i+1) ∧ c.B i ≤ c.B (i+1) ∧ c.T i+2 ≤ c.T (i+1) ∧
      (c.T (i+1)=c.T i+2 → 0<i ∧ i<c.k) := by
  by_cases h : i=0
  · subst i
    have z := c.start
    by_cases e : c.k=0
    · have w := c.last
      rw [e] at w
      omega
    have w := c.real (by omega : 0<c.k)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [Nat.succ_eq_add_one]
  have a := c.real (by omega : j<c.k)
  by_cases h' : j+1=c.k
  · have e := c.last
    rw [←h'] at e
    have b := c.xr j (by omega)
    have d := c.yr j (by omega)
    unfold Chain.S at a
    omega
  have g' : j+1<c.k := by omega
  have b := c.real g'
  have f := c.xm j (j+1) (by omega) g'
  have t := c.ym j (j+1) (by omega) g'
  have s := c.spacing (by omega : j<j+1) g'
  omega

def Chain.zone (c : Chain u r) (i : ℕ) : Finset ℕ :=
  if c.T (i+1)=c.T i+2 then ∅ else Icc (c.A i - 4) (c.A (i+1)+4)

def Chain.faults (c : Chain u r) := (range (c.k+1)).biUnion c.zone

theorem Chain.zone_count (c : Chain u r) (h : i≤c.k) :
    (c.zone i).card + 12*(c.T i+2) ≤ 12*c.T (i+1) := by
  have g := c.progress h
  unfold Chain.zone
  split
  · rw [card_empty]
    omega
  rw [Nat.card_Icc]
  unfold Chain.T at *
  omega

theorem Chain.fault_count (c : Chain u r) : c.faults.card + 24*c.k ≤ 24*r+120 := by
  have aux (j : ℕ) (g : j≤c.k+1) :
      (∑ i ∈ range j, (c.zone i).card) + 24*j ≤ 12*c.T j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := c.zone_count (by omega : j≤c.k)
      have b := ih (by omega)
      rw [sum_range_succ]
      omega
  have t := (card_biUnion_le (s:=range (c.k+1)) (t:=c.zone))
  have f := aux (c.k+1) le_rfl
  rw [c.last.2.2] at f
  unfold Chain.faults
  omega

theorem Chain.perfect (c : Chain u r) (h : i≤c.k) (d : p ∉ c.faults)
    (l : c.A i ≤ p+4) (b : p ≤ c.A (i+1)+4) :
    0<i ∧ i<c.k ∧ c.T (i+1)=c.T i+2 ∧ c.A (i+1) ≤ c.A i+2 := by
  have e : c.T (i+1)=c.T i+2 := by
    by_contra bad
    apply d
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),?_⟩
    rw [Chain.zone,ite_eq_right bad,mem_Icc]
    omega
  have g := c.progress h
  have f := g.2.2.2 e
  have v : c.A (i+1) ≤ c.A i+2 := by
    unfold Chain.T at e
    omega
  exact ⟨f.1,f.2,e,v⟩

end Twins
