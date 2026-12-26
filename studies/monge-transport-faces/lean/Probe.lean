import QuotaValue

/-! A cell probe forces a common positive amount at a single position. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ} {C P : Grid n m}

def pin (h : ℝ) (u : Axis n) (v : Axis m) : Grid n m :=
  fun i j => if i = u ∧ j = v then h else 0

def Admissible (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) : Prop :=
  0 < h ∧ (∀ i, h ≤ a i) ∧ (∀ j, h ≤ b j)

theorem rows_pin (h : ℝ) (u : Axis n) (v : Axis m) :
    rows (pin h u v) = fun i => if i = u then h else 0 := by
  funext i
  by_cases hi : i = u <;> simp [rows, pin, hi]

theorem cols_pin (h : ℝ) (u : Axis n) (v : Axis m) :
    cols (pin h u v) = fun j => if j = v then h else 0 := by
  funext j
  by_cases hj : j = v <;> simp [cols, pin, hj]

theorem pin_quota (ha : Admissible a b h) (u : Axis n) (v : Axis m) :
    Quota a b (pin h u v) := by
  refine ⟨fun i j => by unfold pin; split <;> [exact ha.1.le; exact le_rfl], ?_, ?_⟩
  · rw [rows_pin]
    intro i
    dsimp only
    split <;> [exact ha.2.1 i; exact ha.1.le.trans (ha.2.1 i)]
  · rw [cols_pin]
    intro j
    dsimp only
    split <;> [exact ha.2.2 j; exact ha.1.le.trans (ha.2.2 j)]

theorem pin_le (hp : ∀ i j, 0 ≤ P i j) (u : Axis n) (v : Axis m) :
    pin h u v ≤ P ↔ h ≤ P u v := by
  constructor
  · intro he
    simpa [pin] using he u v
  · intro hh i j
    unfold pin
    split
    · next he => rwa [he.1, he.2]
    · exact hp i j

theorem front_atom (h : ℝ) (u : Axis n) (k : ℕ) :
    front (fun i => if i = u then h else 0) k = if u.val < k then h else 0 := by
  unfold front
  rw [sum_eq_single_of_mem u (mem_univ u)]
  · simp
  · intro i _ hi
    simp [hi]

theorem rect_pin (h : ℝ) (u : Axis n) (v : Axis m) (x : Cut n m) :
    rect (pin h u v) x = if u.val ≤ x.1.val ∧ v.val ≤ x.2.val then h else 0 := by
  unfold rect cdf front
  rw [sum_eq_single_of_mem u (mem_univ u)]
  · dsimp only
    rw [sum_eq_single_of_mem v (mem_univ v)]
    · simp [pin, ite_and, Nat.lt_succ_iff]
    · intro j _ hj
      simp [pin, hj]
  · intro i _ hi
    simp [pin, hi]

/-- Cost of crossing a single cut in the northeast direction. -/
def ramp (h d : ℝ) := max 0 (h - max 0 d)

theorem min_ramp (hh : 0 ≤ h) (s t : ℝ) :
    min s t - min (s-h) t = ramp h (s-t) := by
  unfold ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

def ray (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (x : Cut n m) : Grid n m :=
  fun i j =>
    if i.val ≤ x.1.val ∧ x.2.val < j.val then ramp h (skew a b x)
    else if x.1.val < i.val ∧ j.val ≤ x.2.val then ramp h (-skew a b x)
    else 0

theorem fee_pin (hh : 0 ≤ h) (a : Axis n → ℝ) (b : Axis m → ℝ)
    (i : Axis n) (j : Axis m) (x : Cut n m) :
    fee a b (pin h i j) x = ray a b h x i j := by
  unfold fee ray skew levels
  rw [rows_pin, cols_pin, rect_pin, front_atom, front_atom]
  simp only [Nat.lt_succ_iff]
  by_cases hi : i.val ≤ x.1.val <;> by_cases hj : j.val ≤ x.2.val
  · simp [hi, hj, not_lt_of_ge hj, not_lt_of_ge hi, min_sub_sub_right]
  · simp [hi, hj, lt_of_not_ge hj, min_ramp hh]
  · simp [hi, hj, lt_of_not_ge hi]
    rw [min_comm, min_comm _ (_ - h)]
    exact min_ramp hh _ _
  · simp [hi, hj]

def signal (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (w : Cut n m → ℝ) : Grid n m :=
  fun i j => ∑ x, w x * ray a b h x i j

theorem signal_exact (hb : Balanced a b) (ha : Admissible a b h) (hc : IsMonge C)
    (i : Axis n) (j : Axis m) :
    IsLeast {z | ∃ P, Plan a b P ∧ h ≤ P i j ∧ cost C P - cost C (north a b) = z}
      (signal a b h (bend C) i j) := by
  have he : signal a b h (bend C) i j = penalty a b (bend C) (pin h i j) := by
    simp only [signal, penalty, fee_pin ha.1.le]
  rw [he]
  obtain ⟨⟨P,hp,hL,hloss⟩,hmin⟩ := penalty_exact hb (pin_quota ha i j) hc
  refine ⟨⟨P,hp,(pin_le hp.1 i j).mp hL,hloss⟩, ?_⟩
  rintro z ⟨Q,hq,hij,rfl⟩
  exact hmin ⟨Q,hq,(pin_le hq.1 i j).mpr hij,rfl⟩

end Monge
