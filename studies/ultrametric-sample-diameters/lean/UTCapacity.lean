import UTBalance

/-! # Factorial potential for stock held in reserve -/

namespace TreeD
open Finset
variable {n a k m : ℕ} {s : Stock} {p : Merge} {T : Schedule}

def pot (n : ℕ) (s : Stock) := ∏ z ∈ range (n+1), (s z).factorial
def supply (s : Stock) (T : Schedule) : Stock := fun z => s z + births T z
def debit (s : Stock) (a k : ℕ) : Stock := fun z => if z = a then s z - k else s z
def symmetry (p : Merge) := (takeA p).factorial * (takeB p).factorial
def ties (T : Schedule) := (T.map symmetry).prod

theorem pot_pos (n : ℕ) (s : Stock) : 0 < pot n s :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun _ _ => (Nat.factorial_pos _).ne'))

theorem ties_pos (T : Schedule) : 0 < ties T := by
  induction T with
  | nil => exact Nat.zero_lt_one
  | cons p T ih => exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) ih

theorem debit_rule (ha : a ≤ n) (hk : k ≤ s a) :
    (s a).choose k * k.factorial * pot n (debit s a k) = pot n s := by
  have hm : a ∈ range (n+1) := mem_range.mpr (by omega)
  have he : (∏ z ∈ (range (n+1)).erase a, (debit s a k z).factorial) =
      ∏ z ∈ (range (n+1)).erase a, (s z).factorial := by
    exact prod_congr rfl fun z hz => by rw [debit,ite_eq_right (mem_erase.mp hz).1]
  unfold pot
  rw [← mul_prod_erase _ _ hm, ← mul_prod_erase _ (fun z => (s z).factorial) hm,he]
  rw [← mul_assoc,show debit s a k a = s a - k by simp [debit],
    Nat.choose_mul_factorial_mul_factorial hk]

theorem supply_next (hp : Ready s p) (T : Schedule) :
    debit (debit (supply s (p::T)) p.1 (takeA p)) p.2 (takeB p) = supply (step s p) T := by
  funext z
  have he := step_balance hp z
  change step s p z + spend p z = _ at he
  unfold debit supply
  rw [show births (p::T) z = make p z + births T z from rfl]
  unfold spend at he
  split_ifs at * <;> omega

theorem reserve_ready (hp : Ready s p) (T : Schedule) : Ready (supply s (p::T)) p :=
  ⟨hp.1, hp.2.1.trans (Nat.le_add_right _ _), hp.2.2.trans (Nat.le_add_right _ _)⟩

theorem debit_factor (hp : Ready s p) (hsize : p.1+p.2 ≤ n) (T : Schedule) :
    factor (supply s (p::T)) p * symmetry p * pot n (supply (step s p) T)
    = pot n (supply s (p::T)) := by
  let r := supply s (p::T)
  have hr : Ready r p := reserve_ready hp T
  have h1 := debit_rule (show p.1 ≤ n by omega) hr.2.1
  let l := debit r p.1 (takeA p)
  have h2 : takeB p ≤ l p.2 ∧ (l p.2).choose (takeB p) = (r p.2).choose (takeB p) := by
    by_cases h : p.2 = p.1
    · simp [takeB,h]
    · rw [show l p.2 = r p.2 from ite_eq_right h]
      exact ⟨hr.2.2,rfl⟩
  have h3 := debit_rule (show p.2 ≤ n by omega) h2.1
  rw [h2.2] at h3
  rw [← supply_next hp T]
  change factor r p * symmetry p * pot n (debit l p.2 (takeB p)) = pot n r
  calc
    _ = (r p.1).choose (takeA p) * (takeA p).factorial *
        ((r p.2).choose (takeB p) * (takeB p).factorial *
        pot n (debit l p.2 (takeB p))) := by unfold factor symmetry;ring
    _ = _ := by rw [h3];exact h1

theorem choose_strict (hk : 0 < k) (h : k ≤ m) (h' : m < n) :
    m.choose k < n.choose k := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ h')
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (show k ≤ m by omega))

theorem reserve_factor (hp : Ready s p) (hu : ∀ z ∈ T, Ordered z) :
    factor s p ≤ factor (supply s (p::T)) p ∧
    (factor s p = factor (supply s (p::T)) p ↔ births T p.1 = 0 ∧ births T p.2 = 0) := by
  let r := supply s (p::T)
  have ha := hp.1.1
  have hb := hp.1.2
  have ea : r p.1 = s p.1 + births T p.1 := by
    change s p.1 + (make p p.1 + births T p.1) = _
    rw [make,ite_eq_right (show p.1 ≠ p.1+p.2 by omega),zero_add]
  have eb : r p.2 = s p.2 + births T p.2 := by
    change s p.2 + (make p p.2 + births T p.2) = _
    rw [make,ite_eq_right (show p.2 ≠ p.1+p.2 by omega),zero_add]
  have hl := Nat.choose_le_choose (takeA p) (show s p.1 ≤ r p.1 by omega)
  have hr := Nat.choose_le_choose (takeB p) (show s p.2 ≤ r p.2 by omega)
  refine ⟨Nat.mul_le_mul hl hr, ?_⟩
  change factor s p = factor r p ↔ _
  constructor
  · intro e
    unfold factor at e
    have h1 : births T p.1 = 0 := by
      by_contra! hn
      have hpos : 0 < takeA p := by
        have hne : p.1 ≠ 1 := by
          intro he
          apply hn
          rw [he,born_zero]
          intro q hq
          obtain ⟨x,y⟩ := hu _ hq
          omega
        unfold takeA; split_ifs <;> omega
      have hx := choose_strict hpos hp.2.1 (show s p.1 < r p.1 by omega)
      exact (Nat.mul_lt_mul_of_lt_of_le hx hr (Nat.choose_pos (reserve_ready hp T).2.2)).ne e
    refine ⟨h1,?_⟩
    by_contra! hn
    have hpos : 0 < takeB p := by
      have he : p.1 ≠ p.2 := fun e => hn (e ▸ h1)
      unfold takeB
      split_ifs <;> omega
    have hx := choose_strict hpos hp.2.2 (show s p.2 < r p.2 by omega)
    exact (Nat.mul_lt_mul_of_le_of_lt hl hx (Nat.choose_pos (reserve_ready hp T).2.1)).ne e
  · rintro ⟨hl',hr'⟩
    simp [factor,ea,eb,hl',hr']

end TreeD
