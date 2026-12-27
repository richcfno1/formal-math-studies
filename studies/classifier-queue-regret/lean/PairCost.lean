import Frontier

/-! Single-machine sum of completion times, with two hidden tasks. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue

variable {I : Type} [Fintype I] [LinearOrder I]
variable {b : I → ℝ} {a c : ℝ} {S : Finset I}

structure Times (a c : ℝ) (b : I → ℝ) : Prop where
  positive : 0 < a
  distinct : a < c
  left : ∀ i, a ≤ b i
  right : ∀ i, b i ≤ c

/-- Slots 0, 1 and 2 are the three gaps around two successive pulls from
the unreliable queue. Known tasks in each slot are ordered by key, then index. -/
structure Plan (I : Type) where
  slot : I → Fin 3
  key : I → ℝ

def earlier (P : Plan I) (i j : I) :=
  P.slot i < P.slot j ∨ (P.slot i = P.slot j ∧
    (P.key i < P.key j ∨ (P.key i = P.key j ∧ i < j)))

def pair (P : Plan I) (b : I → ℝ) (i j : I) := if earlier P i j then b i else 0

def ideal (b : I → ℝ) (i j : I) := if i = j then 0 else min (b i) (b j)

def internal (P : Plan I) (b : I → ℝ) :=
  (∑ i, b i) + ∑ i, ∑ j, pair P b i j

def sortedCost (b : I → ℝ) :=
  (∑ i, b i) + (∑ i, ∑ j, ideal b i j) / 2

def cross (x u v : ℝ) (s : Fin 3) :=
  if s = 0 then 2*x else if s = 1 then u+x else u+v

/-- Processing time of each job, plus the earlier job's duration once per pair.
The uncertain chain actually runs in order u, v. -/
def flow (P : Plan I) (b : I → ℝ) (u v : ℝ) :=
  internal P b + 2*u + v + ∑ i, cross (b i) u v (P.slot i)

def offInc (a c : ℝ) (b : I → ℝ) := sortedCost b + 2*a + c + ∑ i, (a + b i)

def offDec (a c : ℝ) (b : I → ℝ) :=
  sortedCost b + 2*c + a + ∑ i, min (2*b i) (a+c)

def Sorted (P : Plan I) (b : I → ℝ) := ∀ i j, earlier P i j → b i ≤ b j

omit [Fintype I] in
theorem exclusive (P : Plan I) (i j : I) (h : i ≠ j) :
    (earlier P i j ∧ ¬earlier P j i) ∨ (earlier P j i ∧ ¬earlier P i j) := by
  unfold earlier
  rcases lt_trichotomy (P.slot i) (P.slot j) with h₁|h₁|h₁
  · simp [h₁,h₁.not_gt,h₁.ne,h₁.ne']
  · rcases lt_trichotomy (P.key i) (P.key j) with h₂|h₂|h₂
    · simp [h₁,h₂,h₂.not_gt,h₂.ne,h₂.ne']
    · rcases lt_or_gt_of_ne h with h|h <;> simp [h₁,h₂,h,h.not_gt]
    · simp [h₁,h₂,h₂.not_gt,h₂.ne,h₂.ne']
  · simp [h₁,h₁.not_gt,h₁.ne,h₁.ne']

theorem internal_eq (P : Plan I) (b : I → ℝ) :
    2 * (internal P b - sortedCost b) =
    ∑ i, ∑ j, (pair P b i j + pair P b j i - ideal b i j) := by
  simp only [internal,sortedCost,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f:=fun i j => pair P b j i)]
  ring

theorem internal_min (P : Plan I) (b : I → ℝ) : sortedCost b ≤ internal P b := by
  have ht : 0 ≤ 2 * (internal P b - sortedCost b) := by
    rw [internal_eq]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    rcases eq_or_ne i j with rfl|h
    · simp [pair,earlier,ideal]
    rcases exclusive P i j h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simp [pair,h₁,h₂,ideal,h]
    · simp [pair,h₁,h₂,ideal,h]
  linarith

theorem internal_sorted {P : Plan I} (hs : Sorted P b) : internal P b = sortedCost b := by
  have ht : 2 * (internal P b - sortedCost b) = 0 := by
    rw [internal_eq]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rcases eq_or_ne i j with rfl|h
    · simp [pair,earlier,ideal]
    rcases exclusive P i j h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simp [pair,h₁,h₂,ideal,h,min_eq_left (hs i j h₁)]
    · simp [pair,h₁,h₂,ideal,h,min_eq_right (hs j i h₁)]
  linarith

omit [Fintype I] in
theorem sorted_slots (s : I → Fin 3) (hm : ∀ i j, s i < s j → b i ≤ b j) :
    Sorted ⟨s,b⟩ b := by
  intro i j h
  rcases h with h | ⟨_,h|⟨h,_⟩⟩
  · exact hm i j h
  · exact le_of_lt h
  · exact le_of_eq h

def liftInc (a c x : ℝ) (s : Fin 3) := cross x a c s - (a+x)
def liftDec (a c x : ℝ) (s : Fin 3) := cross x c a s - min (2*x) (a+c)

theorem splitInc (P : Plan I) (a c : ℝ) (b : I → ℝ) :
    flow P b a c - offInc a c b = internal P b - sortedCost b +
      ∑ i, liftInc a c (b i) (P.slot i) := by
  simp only [flow,offInc,liftInc,sum_sub_distrib]
  ring

theorem splitDec (P : Plan I) (a c : ℝ) (b : I → ℝ) :
    flow P b c a - offDec a c b = internal P b - sortedCost b +
      ∑ i, liftDec a c (b i) (P.slot i) := by
  simp only [flow,offDec,liftDec,sum_sub_distrib]
  ring

theorem offline_inc (ht : Times a c b) :
    (∀ P, offInc a c b ≤ flow P b a c) ∧ ∃ P, flow P b a c = offInc a c b := by
  constructor
  · intro P
    apply sub_nonneg.mp
    rw [splitInc]
    refine add_nonneg (sub_nonneg.mpr (internal_min P b)) (sum_nonneg fun i _ => ?_)
    unfold liftInc cross
    split_ifs <;> linarith [ht.left i,ht.right i]
  · refine ⟨⟨fun _ => 1,b⟩,sub_eq_zero.mp ?_⟩
    rw [splitInc,internal_sorted (sorted_slots _ (by simp))]
    simp [liftInc,cross]

def block (a c x : ℝ) : Fin 3 := if 2*x ≤ a+c then 0 else 2

omit [Fintype I] [LinearOrder I] in
theorem block_dec (a c x : ℝ) : liftDec a c x (block a c x) = 0 := by
  unfold block
  split
  next h => simp [liftDec,cross,min_eq_left h]
  next h => simp [liftDec,cross,min_eq_right (le_of_not_ge h),add_comm c a]

theorem offline_dec (ht : Times a c b) :
    (∀ P, offDec a c b ≤ flow P b c a) ∧ ∃ P, flow P b c a = offDec a c b := by
  constructor
  · intro P
    apply sub_nonneg.mp
    rw [splitDec]
    refine add_nonneg (sub_nonneg.mpr (internal_min P b)) (sum_nonneg fun i _ => ?_)
    unfold liftDec cross
    split_ifs <;> linarith [min_le_left (2*b i) (a+c),min_le_right (2*b i) (a+c),ht.left i]
  · let s i := block a c (b i)
    have hm : ∀ i j, s i < s j → b i ≤ b j := by
      intro i j h
      unfold s block at h
      split_ifs at h <;> first | omega | linarith
    refine ⟨⟨s,b⟩,sub_eq_zero.mp ?_⟩
    rw [splitDec,internal_sorted (sorted_slots s hm)]
    simp [s,block_dec]

end Queue
