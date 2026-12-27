import TreeFiring
import Pivot

/-!
A divisor on the graph obtained from G by replacing each edge by m edges.
The sign of the integral firing potential is chosen to add its Laplacian.
-/

open Finset
namespace Bundle
variable {V : Type} [Fintype V]

def degree (D : V → ℤ) : ℤ := ∑ i, D i

def Effective (D : V → ℤ) : Prop := ∀ i, 0 ≤ D i

def Equivalent (G : SimpleGraph V) (m : ℤ) (D D' : V → ℤ) : Prop :=
  ∃ f, ∀ i, D' i = D i + m * lap G f i

def Covers (G : SimpleGraph V) (m : ℤ) (D E : V → ℤ) : Prop :=
  ∃ f, ∀ i, E i ≤ D i + m * lap G f i

def RankGE (G : SimpleGraph V) (m : ℤ) (D : V → ℤ) (r : ℤ) : Prop :=
  ∀ E, Effective E → degree E ≤ r → Covers G m D E

def Gonality (G : SimpleGraph V) (m r d : ℤ) : Prop :=
  (∃ D, RankGE G m D r ∧ degree D = d) ∧ ∀ D, RankGE G m D r → d ≤ degree D

def quot (m : ℤ) (D : V → ℤ) (i : V) : ℤ := D i / m

def price (m : ℤ) (D : V → ℤ) (i : V) : ℤ := D i % m + 1

def quota (m : ℤ) (D : V → ℤ) : ℤ := degree (quot m D) + 1

def demand (m : ℤ) (D E : V → ℤ) (i : V) : ℤ := quot m D i - (D i - E i) / m

/-- The packet test with the base graph forgotten. -/
def FreeRank (m : ℤ) (D : V → ℤ) (r : ℤ) : Prop :=
  ∀ E, Effective E → degree E ≤ r → degree (demand m D E) < quota m D

variable {m r : ℤ} {D E : V → ℤ} {G : SimpleGraph V}

theorem degree_sub (D E : V → ℤ) : degree (D - E) = degree D - degree E := by
  simp [degree, sum_sub_distrib]

theorem degree_add (D E : V → ℤ) : degree (D + E) = degree D + degree E := by
  simp [degree, sum_add_distrib]

omit [Fintype V] in
theorem decompose (m : ℤ) (D : V → ℤ) (i : V) :
    D i = m * quot m D i + price m D i - 1 := by
  unfold quot price
  have := Int.mul_ediv_add_emod (D i) m
  omega

omit [Fintype V] in
theorem price_range (hm : 1 ≤ m) (D : V → ℤ) (i : V) :
    1 ≤ price m D i ∧ price m D i ≤ m := by
  unfold price
  have := Int.emod_nonneg (D i) (show m ≠ 0 by omega)
  have := Int.emod_lt_of_pos (D i) (show 0 < m by omega)
  omega

theorem degree_eq (m : ℤ) (D : V → ℤ) :
    degree D = m * (quota m D - 1) + degree (price m D) - Fintype.card V := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => decompose m D i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ] at h
  simpa [degree, quota] using h

omit [Fintype V] in
theorem demand_nonneg (hm : 1 ≤ m) (D : V → ℤ) (hE : Effective E) :
    Effective (demand m D E) := by
  intro i
  unfold demand quot
  exact sub_nonneg.mpr (Int.ediv_le_ediv (by omega) (sub_le_self _ (hE i)))

omit [Fintype V] in
theorem demand_le (hm : 1 ≤ m) (D E : V → ℤ) (i : V) (z : ℤ) :
    demand m D E i ≤ z ↔ E i ≤ m * z + price m D i - 1 := by
  rw [demand, sub_le_comm, Int.le_ediv_iff_mul_le (show 0 < m by omega)]
  constructor <;> intro h <;> nlinarith [decompose m D i]

omit [Fintype V] in
theorem fee_le_iff (hm : 1 ≤ m) (D : V → ℤ) (hE : Effective E) (i : V) (b : ℤ) :
    fee m (price m D i) b ≤ E i ↔ b ≤ demand m D E i := by
  rw [fee, max_le_iff, and_iff_right (hE i)]
  have h := demand_le hm D E i (b - 1)
  omega

theorem covers_iff (hm : 1 ≤ m) :
    Covers G m D E ↔ ∃ f, ∀ i, demand m D E i ≤ quot m D i + lap G f i := by
  apply exists_congr
  intro f
  apply forall_congr'
  intro i
  rw [demand_le hm, mul_add]
  have := decompose m D i
  omega

theorem demand_lt (hm : 1 ≤ m) (h : Covers G m D E) :
    degree (demand m D E) < quota m D := by
  obtain ⟨f,hf⟩ := (covers_iff hm).mp h
  have H := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [sum_add_distrib, lap_sum] at H
  unfold quota degree
  omega

theorem free_of_rank (hm : 1 ≤ m) (h : RankGE G m D r) : FreeRank m D r :=
  fun E he hd => demand_lt hm (h E he hd)

variable [DecidableEq V]

theorem degree_unit (i : V) : degree (unitAt i) = 1 := unit_sum i

omit [Fintype V] in
theorem unit_eff (i : V) : Effective (unitAt i) := by
  intro j
  simp [unitAt]
  split <;> omega

omit [DecidableEq V] in
theorem degree_scale (a : ℤ) (D : V → ℤ) :
    degree (fun i => a * D i) = a * degree D := (mul_sum _ _ _).symm

theorem rank_exact [Nonempty V] :
    RankGE G m D r ↔ ∀ E, Effective E → degree E = r → Covers G m D E := by
  refine ⟨fun h E he hd => h E he hd.le, ?_⟩
  intro h E he hd
  let w : V := Classical.arbitrary V
  let A := fun i => (r - degree E) * unitAt w i
  have ha : Effective A := fun i => mul_nonneg (by omega) (unit_eff w i)
  have hd' : degree (E + A) = r := by
    rw [degree_add, degree_scale, degree_unit, mul_one]
    omega
  obtain ⟨f,hf⟩ := h (E + A) (fun i => add_nonneg (he i) (ha i)) hd'
  exact ⟨f, fun i => (le_add_of_nonneg_right (ha i)).trans (hf i)⟩

theorem rank_of_free (hm : 1 ≤ m) (hG : G.IsTree) (h : FreeRank m D r) :
    RankGE G m D r := by
  intro E he hd
  let w := hG.connected.nonempty.some
  let a := degree (quot m D) - degree (demand m D E)
  have ha : 0 ≤ a := by
    have hh := h E he hd
    unfold quota at hh
    unfold a
    omega
  let z := demand m D E - quot m D + fun i => a * unitAt w i
  have hz : degree z = 0 := by
    rw [degree_add, degree_sub, degree_scale, degree_unit, mul_one]
    unfold a
    omega
  obtain ⟨f,hf⟩ := tree_lap hG z hz
  refine (covers_iff hm).mpr ⟨f, ?_⟩
  intro i
  rw [hf]
  simp only [z, Pi.add_apply, Pi.sub_apply]
  have := mul_nonneg ha (unit_eff w i)
  omega

end Bundle
