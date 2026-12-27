import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Fusion
variable {ι : Type*}

structure Graph (ι : Type*) where
  w : ι → ι → ℝ
  pos : ∀ i j, 0 ≤ w i j

structure Mass (ι : Type*) where
  m : ι → ℝ
  pos : ∀ i, 0 < m i

abbrev Flow (ι : Type*) := ι → ι → ℝ

instance : Zero (Graph ι) := ⟨⟨0,fun _ _ => le_rfl⟩⟩
instance : Add (Graph ι) :=
  ⟨fun G H => ⟨G.w+H.w,fun i j => add_nonneg (G.pos i j) (H.pos i j)⟩⟩

def Graph.box (G : Graph ι) (q : Flow ι) := 0 ≤ q ∧ q ≤ G.w

def Graph.tight (G : Graph ι) (q : Flow ι) (x : ι → ℝ) :=
  G.box q ∧ ∀ i j, x j < x i → q i j = G.w i j ∧ q j i = 0

def Graph.greedy (G : Graph ι) (x : ι → ℝ) : Flow ι :=
  fun i j => if x j < x i then G.w i j else 0

variable (G : Graph ι) (x : ι → ℝ) (q : Flow ι)

namespace Graph

theorem greedy_tight : G.tight (G.greedy x) x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    simp only [greedy, Pi.zero_apply]
    split
    · exact G.pos i j
    exact le_rfl
  · intro i j
    unfold greedy
    split
    · exact le_rfl
    exact G.pos i j
  intro i j h
  exact ⟨ite_eq_left h,ite_eq_right h.asymm⟩

end Graph

def Graph.lag (i j : ι) :=
  G.w i j * max (x i - x j) 0 - q i j * (x i - x j)

namespace Graph

theorem lag_pos (hq : G.box q) (i j : ι) : 0 ≤ G.lag x q i j := by
  unfold lag
  rcases le_total (x i - x j) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hq.1 i j) h)
  rw [max_eq_left h]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hq.2 i j) h)


theorem tight_iff (hq : G.box q) :
    G.tight q x ↔ ∀ i j, G.lag x q i j = 0 := by
  constructor
  · intro h i j
    unfold lag
    rcases lt_trichotomy (x j) (x i) with a|a|a
    · rw [max_eq_left (sub_nonneg.mpr a.le),(h.2 i j a).1,sub_self]
    · simp [a]
    rw [max_eq_right (sub_nonpos.mpr a.le),(h.2 j i a).2,mul_zero,zero_mul,sub_self]
  intro h
  refine ⟨hq,fun i j a => ?_⟩
  have ha := h i j
  have hb := h j i
  unfold lag at ha hb
  rw [max_eq_left (sub_nonneg.mpr a.le)] at ha
  rw [max_eq_right (sub_nonpos.mpr a.le),mul_zero] at hb
  exact ⟨mul_right_cancel₀ (sub_ne_zero.mpr a.ne') (sub_eq_zero.mp ha).symm,
    (mul_eq_zero.mp (sub_eq_zero.mp hb).symm).resolve_right (sub_ne_zero.mpr a.ne)⟩

end Graph

variable [Fintype ι]

def divg (i : ι) := ∑ j, (q i j - q j i)
def pair (u v : ι → ℝ) := ∑ i, u i * v i
def Graph.energy := ∑ i, ∑ j, G.w i j * max (x i - x j) 0
def Graph.slack := G.energy x - pair x (divg q)

theorem parts : pair x (divg q) = ∑ i, ∑ j, q i j * (x i - x j) := by
  simp only [pair,divg,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · simp only [mul_comm]
  rw [Finset.sum_comm]
  simp only [mul_comm]

namespace Graph

theorem slack_eq : G.slack x q = ∑ i, ∑ j, G.lag x q i j := by
  simp only [slack,energy,parts,lag,Finset.sum_sub_distrib]


theorem slack_pos (h : G.box q) : 0 ≤ G.slack x q := by
  rw [slack_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => G.lag_pos x q h i j


theorem slack_zero (h : G.box q) : G.slack x q = 0 ↔ G.tight q x := by
  rw [slack_eq,tight_iff G x q h]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => G.lag_pos x q h i j),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => G.lag_pos x q h _ j),
    Finset.mem_univ, forall_const]

end Graph

end Fusion
