import Counterexample

noncomputable section
namespace Wu
open Finset
open scoped Classical

variable {B : ℕ → ℕ} {x y n t i j : ℕ}

/-- Discrete convexity, including the first gap from zero. -/
def diff (B : ℕ → ℕ) (i : ℕ) := B (i+1) - B i
def ConvexGaps (B : ℕ → ℕ) := Monotone (diff B)

theorem upper_chord (v : Valid B) (h : ConvexGaps B) (i : ℕ) :
    B i ≤ i * diff B i := by
  induction i with
  | zero => rw [v.zero,zero_mul]
  | succ i ih =>
    have hh := Nat.mul_le_mul_left (i+1) (h (Nat.le_succ i))
    rw [add_mul,one_mul] at hh
    apply le_trans _ hh
    unfold diff at *
    omega

theorem lower_chord (v : Valid B) (h : ConvexGaps B) (hi : i ≤ j) :
    B i + (j-i)*diff B i ≤ B j := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hh := h hj
    have hv := v.inc (show j < j+1 by omega)
    rw [show j+1-i = j-i+1 by omega,add_mul,one_mul]
    unfold diff at *
    omega

theorem chord (v : Valid B) (h : ConvexGaps B) {r : ℕ} (hr : r ≤ t) :
    r * B t ≤ t * (B t - B (t-r)) := by
  have hs : t-r ≤ t := Nat.sub_le .. 
  have hu := Nat.mul_le_mul_left r (upper_chord v h (t-r))
  have hl := lower_chord v h hs
  rw [Nat.sub_sub_self hr] at hl
  have hm := Nat.mul_le_mul_left (t-r) hl
  have hb := v.inc.monotone hs
  rw [Nat.mul_sub]
  refine Nat.le_sub_of_add_le ?_
  rw [Nat.sub_mul,Nat.sub_mul] at hm
  rw [Nat.sub_mul, Nat.mul_sub] at hu
  have he := Nat.mul_le_mul_right (diff B (t-r)) hr
  have he' := Nat.mul_le_mul_right (B (t-r)+r*diff B (t-r)) hr
  have he'' := Nat.mul_le_mul_right (B t) hr
  nlinarith [Nat.sub_add_cancel (Nat.mul_le_mul_left r he), Nat.sub_add_cancel he', Nat.sub_add_cancel he'']

theorem radius_growth (v : Valid B) (h : ConvexGaps B) (ha : Target B n y)
    (ht : countB B y = t) (j : ℕ) (hn : ¬ done B n (j+1)) :
    B t ^ j ≤ t ^ j * radius B t y (j+1) := by
  have hy : B t < y := ht ▸ ha.left v
  induction j with
  | zero => rw [pow_zero,pow_zero,one_mul,radius_next]; change 1 ≤ y - B (t-0); rw [Nat.sub_zero]; omega
  | succ j ih =>
    have h₁ : ¬ done B n (j+1) := fun hd => hn (done_mono hd (Nat.le_succ _))
    specialize ih h₁
    rw [stopping v ha ht] at h₁
    have hh := chord v h (le_of_lt (not_le.mp h₁))
    have h₂ := Nat.mul_le_mul_left t (Nat.sub_le_sub_right hy.le (B (t-radius B t y (j+1))))
    rw [pow_succ,pow_succ,radius_next]
    calc
      _ ≤ (t^j * radius B t y (j+1)) * B t := Nat.mul_le_mul_right _ ih
      _ = t^j * (radius B t y (j+1) * B t) := mul_assoc _ _ _
      _ ≤ _ := by rw [mul_assoc (t^j) t]; exact Nat.mul_le_mul_left _ (hh.trans h₂)

theorem convex_at (v : Valid B) (h : ConvexGaps B) (ha : Target B n y)
    (ht : countB B y = t) (k : ℕ) (hb : t^(k+1) ≤ B t^k) : done B n (k+1) := by
  by_contra hn
  have h₁ := radius_growth v h ha ht k hn
  rw [stopping v ha ht] at hn
  have hr := not_le.mp hn
  have hc := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (a := t) (n := k) (by omega))
  rw [pow_succ] at hb
  omega

theorem convex_bound (v : Valid B) (h : ConvexGaps B) (ha : available B)
    {k : ℕ} (hb : ∃ T, ∀ t ≥ T, t^(k+1) ≤ B t^k) : bound B k := by
  obtain ⟨T,hT⟩ := hb
  refine ⟨B T,fun n hn hn' => ?_⟩
  obtain ⟨y,hy⟩ := ha n hn'
  have hh := hy.balance
  exact convex_at v h hy rfl k (hT _ ((index_le v).mpr (by omega)))

theorem convex_wu (v : Valid B) (h : ConvexGaps B) (ha : available B)
    {k : ℕ} (hb : Faster B k) : bound B k := by
  obtain ⟨T,hT⟩ := hb 1
  apply convex_bound v h ha
  exact ⟨T,fun t ht => by simpa using (hT t ht).le⟩

end Wu
