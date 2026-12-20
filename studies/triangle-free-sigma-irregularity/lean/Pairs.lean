import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Finite graphs, the literal pair sum, and the deficit of edges. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loop : ∀ x, ¬ adj x x

def Connected (G : Graph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (∃ b, b ∉ S) → ∃ x ∈ S, ∃ y ∉ S, G.adj x y

def Free (G : Graph V) : Prop :=
  ∀ {x y z}, G.adj x y → G.adj x z → ¬ G.adj y z

def N (G : Graph V) (x : V) := univ.filter (G.adj x)
def count {X : Type*} (S : Finset X) : ℤ := S.card
def n (V : Type*) [Fintype V] : ℤ := Fintype.card V
def d (G : Graph V) (x : V) := count (N G x)
def S (G : Graph V) : ℤ := ∑ x, d G x
def Q (G : Graph V) : ℤ := ∑ x, (d G x)^2
def deficit (G : Graph V) : ℤ := n V * S G - 2 * Q G
def twiceSigma (G : Graph V) : ℤ := ∑ x, ∑ y, (d G x - d G y)^2

variable {G : Graph V} {x y : V}
@[simp] theorem mem_N : y ∈ N G x ↔ G.adj x y := by simp [N]

theorem sum_d (G : Graph V) (x : V) :
    d G x = ∑ y, if G.adj x y then 1 else 0 := by
  rw [sum_boole]; rfl

theorem pairs (G : Graph V) : twiceSigma G = 2*(n V * Q G - (S G)^2) := by
  unfold twiceSigma
  have row (x : V) : (∑ y, (d G x - d G y)^2) =
      n V * (d G x)^2 + Q G - 2*d G x*S G := by
    simp only [show ∀ a b : ℤ, (a-b)^2 = a^2 + b^2 - 2*a*b by intros; ring,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rfl
  simp only [row, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, S, Q, n]
  ring

theorem gap (G : Graph V) :
    (n V)^4 - 8*twiceSigma G = (n V^2-4*S G)^2 + 8*n V * deficit G := by
  rw [pairs]; unfold deficit; ring

theorem oriented (G : Graph V) :
    deficit G = ∑ x, ∑ y, if G.adj x y then n V - d G x - d G y else 0 := by
  have row (x : V) (a : ℤ) : (∑ y, if G.adj x y then a else 0) = d G x*a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have col : (∑ x, ∑ y, if G.adj x y then d G y else 0) = Q G := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [show ∀ x, G.adj x y ↔ G.adj y x from fun x => ⟨G.symm,G.symm⟩]
    rw [row, sq]
  have dist (x y : V) :
      (if G.adj x y then n V - d G x - d G y else 0) =
      (if G.adj x y then n V else 0) - (if G.adj x y then d G x else 0) -
      (if G.adj x y then d G y else 0) := by split <;> ring
  simp_rw [dist, sum_sub_distrib]
  rw [col]
  simp_rw [row, ← sum_mul]
  unfold deficit Q S
  simp only [sq]
  ring

theorem Free.disjoint (h : Free G) (e : G.adj x y) :
    Disjoint (N G x) (N G y) := by
  exact disjoint_left.mpr fun _ a b => h e (mem_N.mp a) (mem_N.mp b)

theorem Free.degrees (h : Free G) (e : G.adj x y) : d G x+d G y ≤ n V := by
  have u := card_le_univ (N G x ∪ N G y)
  rw [card_union_of_disjoint (h.disjoint e)] at u
  unfold d count n; omega

def Full (G : Graph V) : Prop := ∃ x y, G.adj x y ∧ d G x + d G y = n V

theorem slack (f : Free G) (b : ¬ Full G) : S G ≤ deficit G := by
  rw [oriented]
  refine sum_le_sum fun x _ => ?_
  refine (sum_d G x).le.trans ?_
  refine sum_le_sum fun y _ => ?_
  split
  · rename_i t
    have ne : d G x + d G y ≠ n V := fun ht => b ⟨x,y,t,ht⟩
    have := f.degrees t
    omega
  · exact le_rfl

theorem nonfull_bound (f : Free G) (b : ¬ Full G) :
    (n V)^2*(2*n V-1) ≤ (n V)^4 - 8*twiceSigma G := by
  rw [gap]
  have nn : 0 ≤ n V := by unfold n; omega
  nlinarith only [mul_nonneg nn (sub_nonneg.mpr (slack f b)),
    sq_nonneg (n V*(n V-1)-4*S G)]

theorem Connected.neighbor (h : Connected G) (hn : 2 ≤ n V) (x : V) :
    ∃ y, G.adj x y := by
  have u : 1 < #(univ : Finset V) := by rw [card_univ]; unfold n at hn; omega
  obtain ⟨b,_,ne⟩ := exists_mem_ne u x
  obtain ⟨a,ha,y,_,e⟩ := h {x} (singleton_nonempty x) ⟨b,by simpa⟩
  obtain rfl := mem_singleton.mp ha
  exact ⟨y,e⟩

theorem pos (e : G.adj x y) : 1 ≤ d G x := by
  have := card_pos.mpr (show (N G x).Nonempty from ⟨y,mem_N.mpr e⟩)
  unfold d count; omega

theorem tiny (h : Connected G) (f : Free G) (hn : 2 ≤ n V) (hu : n V ≤ 3) :
    Full G := by
  have u : (univ : Finset V).Nonempty := by
    rw [← card_pos, card_univ]; unfold n at hn; omega
  obtain ⟨x,_⟩ := u
  obtain ⟨y,e⟩ := h.neighbor hn x
  by_contra b
  have uni {a b : V} (ab : G.adj a b) : N G a = {b} := by
    have le := f.degrees ab
    have ne : d G a + d G b ≠ n V := by
      intro he
      exact ‹¬ Full G› ⟨a,b,ab,he⟩
    have p := pos ab
    have q := pos (G.symm ab)
    have one : #(N G a) = 1 := by unfold d count at *; omega
    obtain ⟨c,hc⟩ := card_eq_one.mp one
    have m := mem_N.mpr ab
    rw [hc,mem_singleton] at m
    rwa [m]
  have outside : ∃ b, b ∉ N G x ∪ N G y := by
    by_contra q
    push Not at q
    have eq : N G x ∪ N G y = univ := eq_univ_iff_forall.mpr q
    have v := card_union_of_disjoint (f.disjoint e)
    rw [eq,card_univ] at v
    exact b ⟨x,y,e,by unfold d count n; omega⟩
  have xx := mem_N.mpr (G.symm e)
  have yy := mem_N.mpr e
  obtain ⟨a,ha,z,hz,t⟩ := h (N G x ∪ N G y) ⟨x,mem_union_right _ xx⟩ outside
  rw [uni e,uni (G.symm e),mem_union,mem_singleton,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hz (mem_union_right _ (mem_N.mpr t))
  · exact hz (mem_union_left _ (mem_N.mpr t))

end
end Irregularity
