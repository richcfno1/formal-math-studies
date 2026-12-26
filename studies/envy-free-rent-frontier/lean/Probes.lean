import Frontier

/-! Identification from aggregate minimum rents with at most two floor changes.
The observer knows a feasible reference price and reads the increase in total. -/
namespace Rent
open Finset

variable {V : Type} {C : V → V → ℤ} {p : V → ℤ}

def slack (C : V → V → ℤ) (p : V → ℤ) (i j : V) := C i j - p i + p j

theorem slack_closed (hc : Closed C) (p : V → ℤ) : Closed (slack C p) := by
  refine ⟨fun i => by simp [slack,hc.1], fun i k j => ?_⟩
  have := hc.2 i k j
  unfold slack
  omega

theorem slack_nn (hp : Supports C p) (i j : V) : 0 ≤ slack C p i j := by
  have := hp i j
  unfold slack
  omega

theorem slack_iff (C : V → V → ℤ) (p z : V → ℤ) :
    Supports C (p + z) ↔ Supports (slack C p) z := by
  unfold Supports
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Pi.add_apply,slack]
  omega

variable [Fintype V] [Nonempty V]

def response (C : V → V → ℤ) (p l : V → ℤ) : ℤ :=
  total (liftFloor (slack C p) l)

/-- The observed value is the actual minimum additional rent with new
lower prices p+l. Uniform translation ensures that this query always succeeds. -/
theorem response_spec (hc : Closed C) (p l : V → ℤ) :
    (∃ x, Supports C x ∧ p + l ≤ x ∧ total x - total p = response C p l) ∧
      ∀ x, Supports C x → p + l ≤ x → response C p l ≤ total x - total p := by
  have hs := slack_closed hc p
  constructor
  · refine ⟨p + liftFloor (slack C p) l, (slack_iff ..).mpr (floor_support hs l),
      fun i => add_le_add (le_refl (p i)) (floor_above hs l i), ?_⟩
    simp [total, response, sum_add_distrib]
  · intro x hx hl
    have hz : Supports (slack C p) (x-p) := (slack_iff ..).mp (by simpa using hx)
    have hb : l ≤ x-p := fun i => le_sub_iff_add_le'.mpr (hl i)
    have he := total_mono (least_above hz hb)
    simpa [total,response,sum_sub_distrib] using he

theorem equal_response {l u : V → ℤ} (hc : Closed C) (p : V → ℤ) (h : l ≤ u) :
    response C p u = response C p l ↔ u ≤ liftFloor (slack C p) l := by
  have hs := slack_closed hc p
  have hle := least_above (floor_support hs u) (h.trans (floor_above hs u))
  constructor
  · intro he
    have heq : liftFloor (slack C p) l = liftFloor (slack C p) u := by
      by_contra hne
      exact (total_strict hle hne).ne he.symm
    rw [heq]
    exact floor_above hs _
  · intro hu
    exact le_antisymm (total_mono (least_above (floor_support hs _) hu)) (total_mono hle)

variable [DecidableEq V]

def ask (i : V) (h : ℤ) (j : V) := if j = i then h else 0

def paired (i j : V) (h : ℤ) (a : V) := max (ask i h a) (ask j 1 a)

theorem single_formula (hc : Closed C) (hp : Supports C p) (i j : V) (h : ℤ) (hh : 0 ≤ h) :
    liftFloor (slack C p) (ask i h) j = max 0 (h - slack C p i j) := by
  have hs := slack_closed hc p
  apply le_antisymm
  · rw [floor_le]
    intro a
    by_cases ha : a = i
    · subst a
      simp [ask]
    · have := slack_nn hp a j
      simp only [ask,ite_eq_right ha]
      omega
  · apply max_le
    · have he : 0 ≤ ask i h j := by unfold ask; split <;> omega
      exact he.trans (floor_above hs _ j)
    · simpa only [ask,ite_true] using floor_ge (slack C p) (ask i h) i j

/-- A secondary request of one cent is free precisely after the implied
bound from i to j is exceeded. Only an equality bit is needed. -/
theorem free_probe (hc : Closed C) (hp : Supports C p) (i j : V) (h : ℤ) (hh : 0 ≤ h) :
    response C p (paired i j h) = response C p (ask i h) ↔ slack C p i j < h := by
  have hs := slack_closed hc p
  have hle : ask i h ≤ paired i j h := fun _ => le_max_left _ _
  rw [equal_response hc p hle]
  constructor
  · intro hu
    have hi : 1 ≤ liftFloor (slack C p) (ask i h) j :=
      le_trans (by simp [paired,ask]) (hu j)
    rw [single_formula hc hp i j h hh] at hi
    omega
  · intro hlt a
    have hb := floor_above hs (ask i h) a
    apply max_le hb
    by_cases ha : a = j
    · subst a
      rw [single_formula hc hp i j h hh]
      simp only [ask,ite_true]
      omega
    · have h0 : 0 ≤ ask i h a := by unfold ask; split <;> omega
      simpa only [ask,ite_eq_right ha] using h0.trans hb

theorem single_response (hc : Closed C) (hp : Supports C p) (i : V) (h : ℤ) (hh : 0 ≤ h) :
    response C p (ask i h) = ∑ j, max 0 (h - slack C p i j) :=
  sum_congr rfl fun j _ => single_formula hc hp i j h hh

end Rent
