import Bijective

namespace Lamont

/-- Number of product iterations needed to enter the one-digit range. -/
def height (b n : ℕ) : ℕ :=
  if 0 < b ∧ b < n then height b (product b n) + 1 else 0
termination_by n
decreasing_by
  rename_i h
  have := product_drop h.1 h.2
  omega

/-- Base zero contributes zero, as do all bases strictly beyond n. -/
def absolute (n : ℕ) := (Finset.range (n+1)).sup (fun b => height b n)

variable {b n q r : ℕ}

theorem small (hle : n ≤ b) : height b n = 0 := by
  rw [height,ite_eq_right (by omega)]

theorem step (hb : 0 < b) (hn : b < n) :
    height b n = height b (product b n) + 1 := by
  rw [height,ite_eq_left ⟨hb,hn⟩]

theorem dominated (b n : ℕ) : height b n ≤ absolute n := by
  by_cases h : b ≤ n
  · exact Finset.le_sup (f:=fun b => height b n) (Finset.mem_range.mpr (by omega))
  rw [small (by omega)]
  exact Nat.zero_le _

theorem maximizing (hn : 0 < n) : ∃ b, 0 < b ∧ b ≤ n ∧ absolute n = height b n := by
  obtain ⟨b,hm,he⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1))
    ⟨1,Finset.mem_range.mpr (by omega)⟩ (fun b => height b n)
  have hf : absolute n = height b n := he
  by_cases hb : b = 0
  · subst b
    rw [height,ite_eq_right (by omega)] at hf
    exact ⟨1, by omega, hn, le_antisymm (by omega) (dominated ..)⟩
  exact ⟨b,by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hm), hf⟩

theorem two_step (hq : 0 < q) (hqb : q ≤ b) (hr : 0 < r) (hrb : r ≤ b) :
    height b (q*b+r) = height b (q*r) + 1 := by
  rw [step (by omega) (by nlinarith),product_step hr hrb,product_small hq hqb]

theorem leading (hqb : q ≤ b) (hr : 0 < r) (hrb : r ≤ b) :
    height b (q*b+r) ≤ q := by
  induction q using Nat.strong_induction_on generalizing r with
  | ind q ih =>
    by_cases hq : q = 0
    · subst q
      simp [small hrb]
    rw [two_step (by omega) hqb hr hrb]
    obtain ⟨u,v,hv,hvb,h⟩ := split (by omega : 0 < b) (Nat.mul_pos (by omega : 0 < q) hr)
    have hu : u < q := by
      by_contra! h'
      nlinarith
    rw [h]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u hu (by omega) hv hvb) hu)

theorem trailing (hq : 0 < q) (hqb : q ≤ b) (hr : 0 < r) (hrb : r ≤ b) :
    height b (q*b+r) ≤ r := by
  rw [two_step hq hqb hr hrb, Nat.mul_comm q r]
  obtain ⟨u,v,hv,hvb,h⟩ := split (by omega : 0 < b) (Nat.mul_pos hr hq)
  have hu : u < r := by
    by_contra! h'
    nlinarith
  rw [h]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (leading (by omega) hv hvb) hu)

theorem multiple (hb : 0 < b) (hqb : q ≤ b) : height b ((q+1)*b) = q := by
  induction q with
  | zero => simpa using small (b:=b) le_rfl
  | succ q ih =>
    rw [Nat.add_mul (q+1),one_mul,two_step (by omega) hqb hb le_rfl,ih (by omega)]

theorem full_left (hr : 0 < r) (hrb : r ≤ b) : height b (b*b+r) = r := by
  rw [two_step (by omega) le_rfl hr hrb, Nat.mul_comm b r]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [multiple (by omega) (by omega)]

end Lamont
