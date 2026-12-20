import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

open Finset
namespace GraphBell
noncomputable section
variable {n k : ℕ}

def edge (k : ℕ) (i j : Fin n) : Prop :=
  i.val + k < j.val ∨ j.val + k < i.val

theorem distance (i j : Fin n) : edge k i j ↔ k < (i.val - j.val) + (j.val - i.val) := by
  unfold edge
  omega

def Stable (n k : ℕ) :=
  {R : Fin n → Fin n → Prop // Equivalence R ∧ ∀ i j, R i j → ¬edge k i j}

def Leader (n k : ℕ) :=
  {f : Fin n → Fin n // ∀ i, i ≤ f i ∧ f i ≤ (i.val + k : ℕ) ∧ f (f i) = f i}

instance : Fintype (Leader n k) := by
  unfold Leader
  infer_instance

def byLeader (f : Leader n k) : Stable n k :=
  ⟨fun i j => f.val i = f.val j,
   ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, by
     intro i j hij
     change f.val i = f.val j at hij
     have hi := f.property i
     have hj := f.property j
     unfold edge
     omega⟩

open Classical in
def block (R : Stable n k) (i : Fin n) : Finset (Fin n) :=
  univ.filter (R.val i)

@[simp] theorem memBlock {R : Stable n k} {i j : Fin n} :
    j ∈ block R i ↔ R.val i j := by simp [block]

theorem self (R : Stable n k) (i : Fin n) : i ∈ block R i :=
  memBlock.mpr (R.property.1.refl i)

def topOf (R : Stable n k) (i : Fin n) :=
  (block R i).max' ⟨i,self R i⟩

theorem related (R : Stable n k) (i : Fin n) : R.val i (topOf R i) :=
  memBlock.mp (max'_mem _ _)

theorem common (R : Stable n k) (i j : Fin n) :
    topOf R i = topOf R j ↔ R.val i j := by
  have eq := R.property.1
  constructor
  · intro h
    exact eq.trans (related R i) (eq.symm (h.symm ▸ related R j : R.val j (topOf R i)))
  · intro h
    have hb : block R i = block R j := by
      ext u
      rw [memBlock,memBlock]
      exact ⟨eq.trans (eq.symm h),eq.trans h⟩
    unfold topOf
    congr 1

def encode (R : Stable n k) : Leader n k :=
  ⟨topOf R, fun i =>
    ⟨le_max' _ _ (self R i), le_of_not_gt (fun h => R.property.2 _ _ (related R i) (Or.inl h)),
       ((common R _ _).mpr (related R i)).symm⟩⟩

def encoding (n k : ℕ) : Stable n k ≃ Leader n k where
  toFun := encode
  invFun := byLeader
  left_inv R := by
    apply Subtype.ext
    funext i j
    exact propext (common R i j)
  right_inv f := by
    apply Subtype.ext
    funext i
    change topOf (byLeader f) i = f.val i
    apply le_antisymm
    · have h := related (byLeader f) i
      change f.val i = f.val (topOf (byLeader f) i) at h
      exact (f.property _).1.trans_eq h.symm
    · exact le_max' _ _ (memBlock.mpr (f.property i).2.2.symm)

instance : Fintype (Stable n k) := Fintype.ofEquiv _ (encoding n k).symm

def bell (k n : ℕ) := Fintype.card (Stable n k)

def Quasigeometric (a : ℕ → ℕ) : Prop :=
  ∃ s r : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, |(a n : ℝ) - s * r ^ n| ≤ 1/2

def Conjecture41 := ∀ k : ℕ, ∃ s r : ℝ, ∃ N : ℕ, 1 ≤ N ∧ k ≤ N ∧
    ∀ n ≥ N, |(bell k n : ℝ) - s * r ^ n| ≤ 1/2

theorem tailEquiv : Conjecture41 ↔ ∀ k, Quasigeometric (bell k) := by
  constructor
  · intro h k
    obtain ⟨s,r,N,hN,_,hb⟩ := h k
    exact ⟨s,r,N,hN,hb⟩
  · intro h k
    obtain ⟨s,r,N,hN,hb⟩ := h k
    exact ⟨s,r,max N k, le_trans hN (le_max_left _ _),le_max_right _ _,fun n hn =>
      hb n (le_trans (le_max_left _ _) hn)⟩
end
end GraphBell
