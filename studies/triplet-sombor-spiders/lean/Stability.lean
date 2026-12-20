import Budget

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V}

namespace Rooted

variable (R : Rooted G)

def excess := ∑ x ∈ R.tail, R.extra x

theorem clean_iff : R.excess = 0 ↔ ∀ x, x ≠ R.root → G.degree x ≤ 2 := by
  rw [excess,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  unfold tail extra
  simp only [mem_erase,mem_univ,and_true]
  exact forall_congr' fun x => imp_congr_right fun n => by have := R.count n; omega

theorem activeSize : ∑ z ∈ R.kids R.root, alive G z = R.active.card := by
  rw [← R.rootNbr,active,← sum_boole]
  rfl

theorem bill :
    (∑ x ∈ R.tail, R.bonus x * alive G x) = gain (G.degree R.root) * R.active.card := by
  rw [← R.activeSize,mul_sum]
  unfold kids bonus
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem cancel :
    (∑ x ∈ R.tail, ((∑ z ∈ R.kids x, alive G z) - alive G x)) = -(R.active.card:ℝ) := by
  have a := R.collect (A:=ℝ) (fun _ z => alive G z)
  rw [← R.split,R.activeSize] at a
  rw [sum_sub_distrib]
  linarith

theorem creditTotal :
    (∑ x ∈ R.tail, R.credit x) =
      ((Fintype.card V:ℝ)-G.degree R.root-1)*base +
      R.active.card*(gain (G.degree R.root)-loss)+2*(R.excess:ℝ) := by
  have s : (∑ x ∈ R.tail, ((R.kids x).card:ℝ))+(G.degree R.root:ℝ)+1=Fintype.card V := by
    exact_mod_cast R.tailCount
  simp only [credit,sum_add_distrib]
  rw [← sum_mul,← mul_sum,← mul_sum,R.bill,R.cancel,excess,Nat.cast_sum]
  rw [← s]
  ring

theorem splitTSO :
    TSO G = (∑ x ∈ R.tail, charge G x) + charge G R.root := by
  rw [wedges R.anti,R.split]
  rfl

theorem stability (d : 3 ≤ G.degree R.root) (m : G.degree R.root + 2 ≤ Fintype.card V) :
    rate (Fintype.card V) (G.degree R.root) +
      ((R.active.card:ℝ)-1)*(gain (G.degree R.root)-loss) + 2*(R.excess:ℝ) ≤ TSO G := by
  rw [R.splitTSO]
  apply le_trans _ (add_le_add (sum_le_sum (s:=R.tail) fun _ j => R.localLow d (mem_erase.mp j).1)
    (R.rootLow (R.activePos m)))
  rw [R.creditTotal,rate]
  exact le_of_eq (by ring)

theorem lower (d : 3 ≤ G.degree R.root) (m : G.degree R.root + 2 ≤ Fintype.card V) :
    rate (Fintype.card V) (G.degree R.root) ≤ TSO G := by
  have f : (1:ℝ) ≤ R.active.card := by exact_mod_cast R.activePos m
  linarith [R.stability d m, mul_nonneg (sub_nonneg.mpr f)
    (show 0 ≤ gain (G.degree R.root)-loss by linarith [gainBounds d]),
    Nat.cast_nonneg (α:=ℝ) R.excess]

theorem rigid (d : 3 ≤ G.degree R.root) (m : G.degree R.root + 2 ≤ Fintype.card V)
    (e : TSO G = rate (Fintype.card V) (G.degree R.root)) :
    R.active.card=1 ∧ ∀ x, x ≠ R.root → G.degree x ≤ 2 := by
  have f : (1:ℝ) ≤ R.active.card := by exact_mod_cast R.activePos m
  have s := R.stability d m
  rw [e] at s
  have z : 0 < gain (G.degree R.root)-loss := by linarith [gainBounds d]
  have k : (R.active.card:ℝ)=1 := by
    by_contra u
    have t := mul_pos (sub_pos.mpr (lt_of_le_of_ne f (Ne.symm u))) z
    linarith [Nat.cast_nonneg (α:=ℝ) R.excess]
  rw [k] at s
  constructor
  · exact_mod_cast k
  apply R.clean_iff.mp
  have : (R.excess:ℝ)=0 := by linarith [Nat.cast_nonneg (α:=ℝ) R.excess]
  exact_mod_cast this

theorem sharp (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (link : ∀ x z, x ∈ R.active → z ∈ R.kids x → G.degree z = 2) :
    TSO G = rate (Fintype.card V) (G.degree R.root) := by
  rw [R.splitTSO,R.rootSharp a clean,sum_congr (show R.tail=R.tail from rfl) (fun _ h => R.localSharp clean link (mem_erase.mp h).1),
    R.creditTotal,a,R.clean_iff.mpr clean,rate]
  push_cast
  ring

end Rooted

end
end Spider
