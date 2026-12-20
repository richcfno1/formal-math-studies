import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

namespace Borders
open Finset
open scoped Classical

abbrev Word := Nat → Bool

def Period (w : Word) (n d : Nat) := ∀ i, i+d<n → w i = w (i+d)

noncomputable def periods (w : Word) (n : Nat) :=
  (range n).filter fun d => 0<d ∧ Period w n d

noncomputable def count (w : Word) (n : Nat) := (periods w n).card

def Copy (w : Word) (i d : Nat) := ∀ j ≤ d, w (i+j)=w (i+d+j)

def Free (w : Word) (n : Nat) :=
  ∀ i d, 0<d → i+2*d<n → ¬Copy w i d

/-- A whole-word overlap is allowed, a proper overlap is not. -/
def Near (w : Word) (n : Nat) :=
  ∀ i d, 0<d → i+2*d<n → Copy w i d → i=0 ∧ i+2*d+1=n

def rhs (w : Word) (n i : Nat) := w (n-1-i)

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | j+1 => p j && every p j

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => tally p j + (p j).toNat

def hit (l r : Word) (d : Nat) :=
  every (fun i => l i == r (d-1-i)) d

def ends (l r : Word) (allow : Nat → Bool) (k : Nat) :=
  tally (fun j => allow (j+1) && hit l r (j+1)) k

def same (l r : Word) := l 0 == r 0
def dub (l : Word) := l 0 == l 1

def weight (l r : Word) :=
  if same l r then 1 else if dub l && dub r then 8 else if dub l || dub r then 4 else 2

def offset (l r : Word) :=
  if same l r then (if dub l || dub r then 64 else 192)
  else if dub l && dub r then 192 else if dub l || dub r then 112 else 128

def Bound (w : Word) (n : Nat) :=
  17*4^(count w n)*weight w (rhs w n)+offset w (rhs w n) ≤ 96*n

variable {w v : Word} {n m d i j k : Nat}

theorem mem_periods : d ∈ periods w n ↔ 0<d ∧ d<n ∧ Period w n d := by
  simp only [periods,mem_filter,mem_range]; tauto

theorem Free.near (h : Free w n) : Near w n :=
  fun i d a b e => (h i d a b e).elim

theorem every_iff {p : Nat → Bool} : every p n ↔ ∀ i<n, p i := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i h
      by_cases e : i=n
      · rwa [e]
      exact b _ (by omega)
    · exact fun f => ⟨f _ (by omega),fun _ h => f _ (by omega)⟩

theorem tally_eq (p : Nat → Bool) :
    tally p n = ((range n).filter (fun i => p i)).card := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,range_add_one,filter_insert]
    have h : n ∉ (range n).filter (fun i => p i) := by simp
    cases e : p n <;> simp [h]

theorem hit_iff (b : d≤n) : hit w (rhs w n) d ↔ Period w n (n-d) := by
  rw [hit,every_iff]
  simp only [beq_iff_eq,rhs]
  constructor
  · intro h i hi
    rw [h i (by omega),show n-1-(d-1-i) = i+(n-d) by omega]
  · intro h i hi
    rw [show n-1-(d-1-i) = i+(n-d) by omega]
    exact h _ (by omega)

theorem count_ends (s : Finset Nat) (a : Nat → Bool) (hk : k<n)
    (h : ∀ d, d ∈ s ↔ 0<d ∧ d<n ∧ Period w n d ∧ n-d≤k ∧ a (n-d)) :
    s.card = ends w (rhs w n) a k := by
  rw [ends,tally_eq]
  refine card_bij' (fun d _ => n-d-1) (fun j _ => n-(j+1)) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨u,v,t,l,r⟩ := (h d).mp hd
    rw [mem_filter,mem_range,Bool.and_eq_true,show n-d-1+1=n-d by omega,
      hit_iff (by omega),show n-(n-d)=d by omega]
    exact ⟨by omega,r,t⟩
  · intro j hj
    rw [mem_filter,mem_range,Bool.and_eq_true] at hj
    rw [h,show n-(n-(j+1))=j+1 by omega]
    exact ⟨by omega,by omega,(hit_iff (by omega)).mp hj.2.2,by omega,hj.2.1⟩
  · intro d hd
    have := (h d).mp hd
    omega
  · intro j hj
    rw [mem_filter,mem_range] at hj
    omega

theorem direct (h : 0<n) :
    count w n = ends w (rhs w n) (fun _ => true) (n-1) := by
  apply count_ends _ _ (by omega)
  intro d
  rw [mem_periods]
  exact ⟨fun ⟨u,v,t⟩ => ⟨u,v,t,by omega,rfl⟩,fun ⟨u,v,t,_⟩ => ⟨u,v,t⟩⟩

end Borders
