import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! The expectation is defined by the tail probabilities of a simple random
walk. A finite barrier proves convergence without assuming finite means. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

structure Graph (V : Type) where
  N : V → Finset V
  symm : ∀ {x y}, y ∈ N x → x ∈ N y
  loop : ∀ x, x ∉ N x

def Connected (G : Graph V) : Prop :=
  ∀ y, ∃ r : V → ℕ, r y = 0 ∧ ∀ x, x ≠ y → ∃ z ∈ G.N x, r z < r x

def deg (G : Graph V) (x : V) : ℝ := (G.N x).card

/-- The probability of avoiding y through times 0,...,t, given initial x. -/
def survive (G : Graph V) (y : V) : ℕ → V → ℝ
  | 0, x => if x = y then 0 else 1
  | t+1, x => if x = y then 0 else (∑ z ∈ G.N x, survive G y t z) / deg G x

def trunc (G : Graph V) (x y : V) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, survive G y i x

def H (G : Graph V) (x y : V) : ℝ := ⨆ t, trunc G x y t
def lap (G : Graph V) (f : V → ℝ) (x : V) := ∑ z ∈ G.N x, (f x - f z)

variable {G : Graph V} {x y : V}

omit [Fintype V] in
theorem deg_pos (h : Connected G) (a : x ≠ y) : 0 < deg G x := by
  obtain ⟨_,_,r⟩ := h y
  obtain ⟨z,b,_⟩ := r x a
  have t := card_pos.mpr (show (G.N x).Nonempty from ⟨z,b⟩)
  unfold deg; exact_mod_cast t

omit [Fintype V] in
theorem survive_nn (G : Graph V) (y : V) (t : ℕ) (x : V) : 0 ≤ survive G y t x := by
  induction t generalizing x with
  | zero => rw [survive]; split <;> simp
  | succ t ih =>
    rw [survive]
    split
    · exact le_rfl
    exact div_nonneg (sum_nonneg (fun i _ => ih i)) (by unfold deg; positivity)

omit [Fintype V] in
theorem trunc_mono (G : Graph V) (x y : V) : Monotone (trunc G x y) := by
  intro a b le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun i _ _ => survive_nn G y i x)

omit [Fintype V] in
theorem trunc_self (G : Graph V) (y : V) (t : ℕ) : trunc G y y t = 0 := by
  apply sum_eq_zero
  intro i _
  cases i <;> simp [survive]

omit [Fintype V] in
theorem trunc_step (a : x ≠ y) (G : Graph V) (t : ℕ) :
    trunc G x y (t+1) = 1 + (∑ z ∈ G.N x, trunc G z y t) / deg G x := by
  rw [trunc,sum_range_succ']
  simp only [survive,a,↓reduceIte,trunc]
  simp_rw [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,add_comm]

theorem bounded (h : Connected G) (x y : V) : BddAbove (Set.range (trunc G x y)) := by
  obtain ⟨r,_,step⟩ := h y
  let c : ℝ := 2*(Fintype.card V : ℝ)+1
  let L := ∑ z, r z
  let w : V → ℝ := fun z => c^(L-r z)
  have hc : 1 ≤ c := by unfold c; simp
  have lo (z : V) : 1 ≤ w z := one_le_pow₀ hc
  have up (z : V) : w z ≤ c^L := pow_le_pow_right₀ hc (Nat.sub_le ..)
  have lower (v : V) (a : v ≠ y) : deg G v * (w v + 1) ≤ ∑ z ∈ G.N v, w z := by
    obtain ⟨z,m,d⟩ := step v a
    have t : r v ≤ L := single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have q : w v*c ≤ w z := by
      unfold w
      rw [← pow_succ]
      exact pow_le_pow_right₀ hc (by omega)
    have u : deg G v ≤ (Fintype.card V : ℝ) := by
      unfold deg; exact_mod_cast card_le_univ (G.N v)
    have e : 0 ≤ deg G v := (deg_pos h a).le
    refine le_trans ?_ (single_le_sum (f:=w) (fun i _ => by linarith [lo i]) m)
    have vc : 2*deg G v ≤ c := by unfold c; linarith
    nlinarith only [lo v,q,vc,e, mul_nonneg e (sub_nonneg.mpr (lo v)),
      mul_nonneg (show 0 ≤ w v by linarith [lo v]) (sub_nonneg.mpr vc)]
  have bound (t : ℕ) (v : V) : trunc G v y t ≤ c^L - w v := by
    induction t generalizing v with
    | zero => simp [trunc,up]
    | succ t ih =>
      by_cases eq : v=y
      · subst v; rw [trunc_self]; linarith [up y]
      rw [trunc_step eq,← le_sub_iff_add_le',div_le_iff₀ (deg_pos h eq)]
      have u := sum_le_sum (s:=G.N v) (fun z _ => ih z)
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at u
      have b := lower v eq
      unfold deg at *
      linarith
  exact ⟨c^L - w x,by rintro _ ⟨i,rfl⟩; exact bound i x⟩

theorem converges (h : Connected G) (x y : V) :
    Tendsto (trunc G x y) atTop (𝓝 (H G x y)) :=
  tendsto_atTop_ciSup (trunc_mono ..) (bounded h x y)

omit [Fintype V] in
@[simp] theorem self (G : Graph V) (y : V) : H G y y = 0 := by
  simp [H,trunc_self]

theorem first_step (h : Connected G) (a : x ≠ y) :
    lap G (fun z => H G z y) x = deg G x := by
  have lim := (tendsto_add_atTop_iff_nat 1).mpr (converges h x y)
  simp_rw [trunc_step a] at lim
  have u := tendsto_finsetSum (G.N x) (fun z _ => converges h z y)
  have e := tendsto_nhds_unique lim
    (tendsto_const_nhds.add (u.div_const (deg G x)))
  have k := (eq_div_iff (deg_pos h a).ne').mp (sub_eq_of_eq_add' e)
  rw [lap,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold deg at *
  linarith

end
end Broom
