import Optimum

/-!
# Arbitrary prescribed relative spacings

A swap on the prescribed indices transfers a constrained instance to
a free one. Equal spacing on all remaining indices is necessary and
sufficient for attaining the optimal value with suitable probabilities.
-/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {g : ℝ}
variable {S : Finset ℕ} {u : ℕ → ℝ}

def splice (S : Finset ℕ) (u r : ℕ → ℝ) (i : ℕ) := if i ∈ S then u i else r i

def Pinned (n : ℕ) (S : Finset ℕ) (u r : ℕ → ℝ) : Prop :=
  ∀ i < n, i ∈ S → r i = u i

theorem splice_ladder (S : Finset ℕ) (hu : Ladder u) (hr : Ladder r) : Ladder (splice S u r) := by
  intro i
  unfold splice
  split
  · exact hu i
  exact hr i

theorem swap_product (h : Pinned n S u r) (f : ℝ → ℝ) (g : ℝ) :
    (∏ i ∈ range n, f (splice S u (geometric g) i)) *
    (∏ i ∈ range n, f (splice S (geometric g) r i)) =
      (∏ i ∈ range n, f (r i)) * (f g)^n := by
  have he : (f g)^n = ∏ _i ∈ range n, f g := by simp
  rw [he, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  by_cases hs : i ∈ S
  · simp [splice, hs, geometric, h i (mem_range.mp hi) hs]
  simp [splice, hs, geometric, mul_comm]

theorem splice_transfer (hu : Ladder u) (hg : 1 < g) (hp : Pinned n S u r)
    (he : price r n = price (splice S u (geometric g)) n) :
    price (splice S (geometric g) r) n = g^n := by
  have h := swap_product hp id g
  change price (splice S u (geometric g)) n * price (splice S (geometric g) r) n =
    price r n * g^n at h
  rw [he] at h
  exact mul_left_cancel₀ (price_pos (splice_ladder S hu (geometric_ladder hg)) _).ne' h

theorem pinned_scale (hb : Mix b) (hu : Ladder u) (hg : 1 < g) (hr : Ladder r)
    (hp : Pinned n S u r) (he : price r n = price (splice S u (geometric g)) n) :
    scale b (splice S u (geometric g)) n ≤ scale b r n := by
  have h := scale_bound hb (splice_ladder S (geometric_ladder hg) hr) hg (splice_transfer hu hg hp he)
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le (base_ge hb hg n))).mp
  have hs : scale b (splice S u (geometric g)) n * scale b (splice S (geometric g) r) n =
      scale b r n * factor b g ^ n := swap_product hp (factor b) g
  rw [← hs]
  exact mul_le_mul_of_nonneg_left h (scale_pos hb (splice_ladder S hu (geometric_ladder hg)) n).le

theorem pinned_unique (hb : Mix b) (hu : Ladder u) (hg : 1 < g) (hn : 0 < n)
    (hp : Pinned n S u r) (hf : Feasible n (price (splice S u (geometric g)) n) r w)
    (h : Guarantees n (price (splice S u (geometric g)) n) b r w
      (value b (scale b (splice S u (geometric g)) n))) (hk : k < n) :
    r k = splice S u (geometric g) k ∧ w k = weights b (value b (scale b r n)) r k := by
  have hL := splice_ladder S hu (geometric_ladder hg)
  have he : scale b r n = scale b (splice S u (geometric g)) n := by
    rcases (pinned_scale hb hu hg hf.1 hp hf.2.1).eq_or_lt with ht|hl
    · exact ht.symm
    exact ((value_strict hb (scale_ge hb hL n) hl).not_ge (fixed_bound hb hn hf h)).elim
  rw [← he] at h
  refine ⟨?_,fixed_rigidity hb hf h hk⟩
  by_cases hs : k ∈ S
  · simp [splice, hs, hp k hk hs]
  have hm : scale b (splice S u (geometric g)) n * scale b (splice S (geometric g) r) n =
      scale b r n * factor b g ^ n := swap_product hp (factor b) g
  rw [he] at hm
  have hh := scale_rigid hb (splice_ladder S (geometric_ladder hg) hf.1) hg
    (splice_transfer hu hg hp hf.2.1) (mul_left_cancel₀ (scale_pos hb hL n).ne' hm) hk
  simpa [splice,hs,geometric] using hh

theorem pinned_optimum (hb : Mix b) (hu : Ladder u) (hg : 1 < g) (hn : 0 < n)
    (S : Finset ℕ) :
    let z := splice S u (geometric g)
    IsGreatest {R | ∃ r w, Pinned n S u r ∧ Feasible n (price z n) r w ∧
      Guarantees n (price z n) b r w R} (value b (scale b z n)) := by
  intro z
  have hL := splice_ladder S hu (geometric_ladder hg)
  refine ⟨⟨z,_,fun i _ hi => by simp [z,splice,hi],weights_opt hb hL hn⟩, ?_⟩
  rintro R ⟨r,w,hp,hf,h⟩
  apply (fixed_bound hb hn hf h).trans
  rcases (pinned_scale hb hu hg hf.1 hp hf.2.1).eq_or_lt with he|hl
  · exact le_of_eq (congrArg (value b) he.symm)
  exact (value_strict hb (scale_ge hb hL n) hl).le

end Menu
