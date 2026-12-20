import Ordinary

namespace Scatter

open Finset

def ceilRoot (n : ℕ) : ℕ := if n.sqrt*n.sqrt = n then n.sqrt else n.sqrt+1

theorem ceilRoot_spec (n t : ℕ) : ceilRoot n ≤ t ↔ n ≤ t*t := by
  have h := Nat.sqrt_le n
  have l := Nat.lt_succ_sqrt n
  unfold ceilRoot
  split
  · rename_i e
    constructor
    · intro a
      exact e.symm.trans_le (Nat.mul_self_le_mul_self a)
    · intro a
      by_contra! g
      have := Nat.mul_self_le_mul_self (show t+1 ≤ n.sqrt from g)
      nlinarith
  · rename_i e
    constructor
    · intro a
      exact l.le.trans (Nat.mul_self_le_mul_self a)
    · intro a
      by_contra! g
      have := Nat.mul_self_le_mul_self (show t ≤ n.sqrt by omega)
      omega

theorem floors (n : ℕ) : n.sqrt ≤ ceilRoot n := by unfold ceilRoot; split <;> omega

/-- The two guards as printed on p. 163. Here floor n and ceil n both equal n. -/
def printed (n : ℕ) (s : ℤ) :=
  (n*n ≤ n ∧ n < n*n → 2-(n.sqrt:ℤ) ≤ s) ∧
  (n*n ≤ n ∧ n < n*n → 2-(ceilRoot n:ℤ) ≤ s)

theorem vacuous (n : ℕ) (s : ℤ) : printed n s := by unfold printed; omega

def first (n : ℕ) := n.sqrt*n.sqrt ≤ n ∧ n < n.sqrt*ceilRoot n
def second (n : ℕ) := n.sqrt*ceilRoot n ≤ n ∧ n < ceilRoot n*ceilRoot n

/-- The source restatement on p. 165, including its strict endpoints. -/
def claim (n : ℕ) (s : ℤ) : Prop :=
  (first n → 2-(n.sqrt:ℤ) ≤ s) ∧ (second n → 2-(ceilRoot n:ℤ) ≤ s)

theorem nonsquare {n : ℕ} (h : n.sqrt*n.sqrt ≠ n) : first n ∨ second n := by
  unfold first second
  rw [ceilRoot,ite_eq_right h]
  have a := Nat.sqrt_le n
  have b : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  omega

def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : Graph V), G.Connected univ → ¬G.Clique univ →
    ∀ s, G.NIS s → claim (Fintype.card V) s

open Wheels

theorem defeats {b m : ℕ} (p : 5 ≤ m) (q : b ≤ 5) :
    -(m:ℤ) < 2-((Fintype.card (Vertex b m)).sqrt:ℤ) ∧
    -(m:ℤ) < 2-(ceilRoot (Fintype.card (Vertex b m)):ℤ) := by
  rw [size]
  have e : ceilRoot (b+1+6*m) ≤ m+1 :=
    (ceilRoot_spec _ _).mpr (by nlinarith)
  have := floors (b+1+6*m)
  omega

theorem all_orders (n : ℕ) (hn : 31 ≤ n) :
    ∃ (V : Type) (_inst : Fintype V) (G : Graph V) (s v : ℤ),
      Fintype.card V=n ∧ G.Connected univ ∧ ¬G.Clique univ ∧ G.NIS s ∧ G.VNS v ∧
      s < 2-(n.sqrt:ℤ) ∧ s < 2-(ceilRoot n:ℤ) ∧
      (n.sqrt*n.sqrt ≠ n → ¬ claim n s) ∧ (n:ℤ) ≤ 3*(v-s)+9 := by
  let m := (n-1)/6
  let b := (n-1)%6
  have p : 5 ≤ m := by unfold m; omega
  have q : b ≤ 5 := by unfold b; omega
  have num : Fintype.card (Vertex b m) = n := by rw [size]; unfold b m; omega
  have z := defeats p q
  rw [num] at z
  refine ⟨Vertex b m,inferInstance,fan b m,-(m:ℤ),(m:ℤ)-1,num,connected _ _,
    incomplete _ (by omega),nis _ (by omega),vns _ (by omega),z.1,z.2,?_,?_⟩
  · intro u h
    exact (nonsquare u).elim (fun t => (not_le.mpr z.1) (h.1 t))
      (fun t => (not_le.mpr z.2) (h.2 t))
  · rw [size] at num
    omega

theorem roots {n f : ℕ} (lo : f*f ≤ n) (hi : n < (f+1)*(f+1)) : n.sqrt=f := by
  have a := Nat.sqrt_lt.mpr hi
  have b : ¬n.sqrt < f := fun h => not_lt.mpr lo (Nat.sqrt_lt.mp h)
  omega

theorem branch_two : second 31 ∧ ¬ claim 31 (-(5:ℤ)) := by
  have e : Nat.sqrt 31=5 := roots (by decide) (by decide)
  unfold claim first second ceilRoot
  rw [e]
  decide

theorem counterexample : ¬ Conjecture := by
  intro h
  have e := h _ (fan 0 5) (connected _ _) (incomplete _ (by decide)) _ (nis _ (by decide))
  rw [size] at e
  exact branch_two.2 e

theorem other_branch : ¬ claim (Fintype.card (Vertex 0 6)) (-(6:ℤ)) ∧
    first (Fintype.card (Vertex 0 6)) ∧ (fan 0 6).NIS (-(6:ℤ)) := by
  rw [size]
  have e : Nat.sqrt 37=6 := roots (by decide) (by decide)
  change ¬claim 37 _ ∧ first 37 ∧ _
  unfold claim first second ceilRoot
  rw [e]
  exact ⟨by decide,by decide,nis _ (by decide)⟩

end Scatter
