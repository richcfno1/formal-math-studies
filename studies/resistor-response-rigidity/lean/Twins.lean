import Masks

/-!
Two kinds of independent arms. Each has baseline current 1/4 and
increment 1/8 under a unit shunt, with unequal open-circuit voltages.
-/

namespace Shunt
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def arm (b : Bool) : ℝ := if b then 1/7 else 1/2

def loss (b : Bool) : ℝ := if b then 0 else 1/2

def direct (b : Bool) : ℝ := if b then 1/4 else 0

def star (q : V → Bool) : Net V where
  feed i := arm (q i)
  leak i := loss (q i)
  edge _ _ := 0
  bypass := ∑ i, direct (q i)
  feed_pos i := by cases q i <;> norm_num [arm]
  leak_nn i := by cases q i <;> norm_num [loss]
  edge_nn _ _ := le_rfl
  symm _ _ := rfl
  diag _ := rfl
  bypass_nn := sum_nonneg fun i _ => by cases q i <;> norm_num [direct]

def level (b : Bool) : ℝ := if b then 1 else 1/2

def armCurrent (b : Bool) (r : ℝ) :=
  direct b + arm b * (1 - arm b / (arm b + loss b + r))

omit [DecidableEq V] in
theorem star_voltage (q : V → Bool) {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) (i : V) :
    voltage (star q) g i = arm (q i) / (arm (q i) + loss (q i) + g i) := by
  have hp : 0 < arm (q i) + loss (q i) + g i :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ((star q).feed_pos i)
      ((star q).leak_nn i)) (hg i)
  have he := congrFun (volt_eq (star q) hg) i
  rw [eq_div_iff hp.ne', mul_comm]
  simpa [nodal_apply,star] using he

omit [DecidableEq V] in
theorem star_base (q : V → Bool) (i : V) : base (star q) i = level (q i) := by
  rw [base,star_voltage q (g := 0) (fun _ => le_rfl)]
  cases q i <;> norm_num [level,arm,loss]

omit [DecidableEq V] in
theorem star_response (q : V → Bool) {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) :
    response (star q) g = ∑ i, armCurrent (q i) (g i) := by
  unfold response
  simp_rw [star_voltage q hg]
  simp [star,armCurrent,sum_add_distrib]

theorem star_match (p q : V → Bool) : Match (star p) (star q) := by
  rw [match_iff, binary_iff]
  intro g hg
  rw [star_response p (binary_nn hg),star_response q (binary_nn hg)]
  apply sum_congr rfl
  intro i _
  rcases hg i with h | h <;> rw [h] <;> cases p i <;> cases q i <;>
    norm_num [armCurrent,arm,loss,direct]

def plus (x y : V → ℝ) (i : V) : Bool := decide (y i < x i)

omit [DecidableEq V] in
theorem star_sign (x y : V → ℝ) (i : V) :
    base (star (plus y x)) i < base (star (plus x y)) i ↔ y i < x i := by
  rw [star_base,star_base]
  rcases lt_trichotomy (y i) (x i) with h | h | h
  · norm_num [level,plus,h,h.not_gt]
  · norm_num [level,plus,h]
  · norm_num [level,plus,h,h.not_gt]

omit [DecidableEq V] in
theorem star_distinct {x y : V → ℝ} (hne : x ≠ y) :
    star (plus x y) ≠ star (plus y x) := by
  intro he
  apply hne
  funext i
  apply le_antisymm
  · apply le_of_not_gt
    rw [← star_sign,he]
    exact lt_irrefl _
  · apply le_of_not_gt
    rw [← star_sign,he]
    exact lt_irrefl _

omit [DecidableEq V] in
theorem star_forced (x y : V → ℝ) (S : Finset V) :
    Forced (base (star (plus x y))) (base (star (plus y x))) S ↔ Forced x y S := by
  simp only [Forced,Hit,star_sign]

/-- Pair masks include singleton masks by taking i = j. The two taps can
share a fixed, arbitrarily chosen intermediate setting on each row. -/
def duo (i j : V) (r : ℝ) (z : V → ℝ) (k : V) :=
  if k ∈ ({i,j} : Finset V) then r else z k

omit [Fintype V] in
theorem duo_patch (i j : V) {r : ℝ} (hr : 0 < r ∧ r < 1) (z : V → ℝ) :
    Patch {i,j} z (duo i j r z) := by
  constructor
  · exact fun k hk => by simpa only [duo,ite_eq_left hk] using hr
  · exact fun k hk => by simp only [duo,ite_eq_right hk]

/-- The two-arm cancellation is exact for every common setting r. -/
theorem duo_exact (x y : V → ℝ) (i j : V) {r : ℝ} (hr : 0 < r ∧ r < 1)
    {z : V → ℝ} (hz : Binary z) :
    response (star (plus x y)) (duo i j r z) ≠ response (star (plus y x)) (duo i j r z) ↔
      Forced x y {i,j} := by
  have hm := star_match (plus x y) (plus y x)
  have hg := duo_patch i j hr z
  have he := star_forced x y {i,j}
  refine ⟨?_, fun hf => forced_ne hm hz hg (he.mpr hf)⟩
  intro hn h
  have hh : Hit x y {i,j} ↔ Hit y x {i,j} := h
  have hs : Hit x y {i,j} := by
    by_contra hh'
    apply hn
    apply patch_eq hm hz hg
    · simpa only [Hit,star_sign] using hh'
    · simpa only [Hit,star_sign] using mt hh.mpr hh'
  have hs' := hh.mp hs
  simp [Hit] at hs hs'
  have hij : i ≠ j := by
    intro h'
    subst i
    simp at hs hs'
    linarith
  apply hn
  have hnn := patch_nn hz hg
  rw [star_response _ hnn,star_response _ hnn,← sub_eq_zero,← sum_sub_distrib]
  let f := fun k => armCurrent (plus x y k) (duo i j r z k) -
    armCurrent (plus y x k) (duo i j r z k)
  have hout : ∀ k ∈ (univ : Finset V), k ∉ ({i,j} : Finset V) → f k = 0 := by
    intro k _ hk
    unfold f
    rw [hg.2 k hk]
    rcases hz k with e | e <;> rw [e] <;> cases plus x y k <;> cases plus y x k <;>
      norm_num [armCurrent,arm,loss,direct]
  change ∑ k, f k = 0
  rw [← sum_subset (subset_univ {i,j}) hout, sum_insert (by simpa using hij), sum_singleton]
  rcases hs with hi | hj <;> rcases hs' with hi' | hj'
  · linarith
  · simp [f,plus,duo,hi,hi.not_gt,hj',hj'.not_gt]
  · simp [f,plus,duo,hj,hj.not_gt,hi',hi'.not_gt]
  · linarith

end
end Shunt
