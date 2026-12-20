import Envelope

namespace Lamont

variable {b n q r a d : ℕ}

/-- A two-digit number attains the upper bound from its leading digit
exactly when the deficit of its trailing digit can be amplified q! times. -/
theorem factorial_test (hqb : q ≤ b) (hr : 0 < r) (he : r+d=b) :
    height b (q*b+r) = q ↔ q.factorial*d < b := by
  induction q generalizing r d with
  | zero =>
    have hrb : r ≤ b := by omega
    simp [small hrb]
    omega
  | succ q ih =>
    rw [two_step (by omega) hqb hr (by omega),Nat.add_right_cancel_iff,
      Nat.factorial_succ, Nat.mul_comm (q+1) q.factorial,Nat.mul_assoc]
    have he' : (q+1)*r+(q+1)*d = (q+1)*b := by rw [← Nat.mul_add,he]
    by_cases h : (q+1)*d < b
    · have hs : (q+1)*r=q*b+(b-(q+1)*d) := by nlinarith [Nat.sub_add_cancel h.le]
      rw [hs]
      exact ih (by omega) (by omega) (by omega)
    have hq : (q+1)*r ≤ q*b := by nlinarith
    obtain ⟨u,v,hv,hvb,hu⟩ := split (by omega : 0 < b)
      (show 0 < (q+1)*r by nlinarith)
    have huq : u < q := by by_contra! hc; nlinarith
    have hl := leading (le_trans huq.le (by omega)) hv hvb
    rw [hu]
    have hf := Nat.factorial_pos q
    constructor <;> intro hc <;> nlinarith

def cutoff (q : ℕ) := q * (q+1).factorial - q

theorem all_large (hq : 0 < q) (hn : cutoff q < n) :
    ∃ b, 0 < b ∧ height b n = q := by
  obtain ⟨m,r,hr,hrq,he⟩ := split (show 0 < q+1 by omega) (show 0 < n by omega)
  let b := m+1
  let d := q+1-r
  have hd : d ≤ q := by unfold d; omega
  have hh : n + d = (q+1)*b := by unfold b d; nlinarith [Nat.sub_add_cancel hrq]
  have hb : q.factorial*q ≤ b := by
    by_contra! hc
    unfold cutoff at hn
    have hz : q * (q+1).factorial < n + q := by omega
    rw [Nat.factorial_succ] at hz
    nlinarith [Nat.mul_le_mul_left (q+1) hc]
  have hqb : q ≤ b := by nlinarith [Nat.factorial_pos q]
  have hy : q.factorial*d < b := by
    by_cases h : d = q
    · unfold cutoff at hn
      have hz : q * (q+1).factorial < n + q := by omega
      rw [Nat.factorial_succ] at hz
      apply Nat.lt_of_mul_lt_mul_left (a:=q+1)
      rw [h] at hh ⊢
      nlinarith
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos q)) hb
  have hl : d < b := by nlinarith [Nat.factorial_pos q]
  refine ⟨b,by omega,?_⟩
  have he' : n = q*b+(b-d) := by nlinarith [Nat.sub_add_cancel hl.le]
  rw [he']
  exact (factorial_test hqb (by omega) (by omega : b-d+d=b)).mpr hy

theorem uniform (hq : 0 < q) (hn : cutoff q < n) : q ≤ absolute n := by
  obtain ⟨b,_,he⟩ := all_large hq hn
  exact he ▸ dominated b n

theorem level_bounds (he : absolute n = a) :
    a*(a+1) ≤ n ∧ n ≤ cutoff (a+1) := by
  exact ⟨he ▸ absolute_bound n,by
    by_contra! hc
    have := uniform (by omega : 0 < a+1) hc
    omega⟩

theorem conjecture8 (a : ℕ) :
    BddBelow {n : ℕ | 0 < n ∧ absolute n = a} ∧
    BddAbove {n : ℕ | 0 < n ∧ absolute n = a} := by
  exact ⟨⟨a*(a+1),fun _ he => (level_bounds he.2).1⟩,
         ⟨cutoff (a+1),fun _ he => (level_bounds he.2).2⟩⟩

theorem zero_level (hn : 0 < n) : absolute n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have := (level_bounds h).2
    have : n ≤ 1 := by simpa [cutoff] using this
    omega
  · rintro rfl
    nlinarith [absolute_bound 1]

end Lamont
