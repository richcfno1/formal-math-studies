import Harris

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem ones_congr {w v : Word n} {s k : ℕ}
    (h : ∀ i ∈ seg n s k, w i = v i) : ones w s k = ones v s k :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem step_ones {j : Fin n} {w v : Word n} (h : Step j w v) (s k : ℕ) :
    ones w s k ≤ ones v s k := by
  apply sum_le_sum
  intro i _
  by_cases e : i=j
  · subst i; exact h.2
  rw [h.1 i e]

theorem step_strict {j : Fin n} {w v : Word n} (h : Step j w v)
    (lt : digit (w j) < digit (v j)) {s k : ℕ} (hj : j ∈ seg n s k) :
    ones w s k < ones v s k := by
  refine sum_lt_sum ?_ ⟨j,hj,lt⟩
  intro i _
  by_cases e : i=j
  · subst i; exact h.2
  rw [h.1 i e]

theorem first_fixed {j : Fin n} {w v : Word n} (h : Step j w v)
    {k : ℕ} (hj : k ≤ j.val) : ones w 0 k = ones v 0 k := by
  apply ones_congr
  intro i hi
  rw [mem_seg] at hi
  exact h.1 i (by rintro rfl; omega)

def tail (n L : ℕ) := seg n (n-L) L

theorem normal_down {L : ℕ} (hL : L+L ≤ n) : Down (tail n L) Normal := by
  intro j hj w v h hv
  rw [tail,mem_seg] at hj
  apply separated.mpr
  intro s k hs hk
  rw [first_fixed h (k := k) (by omega)]
  exact le_trans (step_ones h s k) (hv _ _ hk)

def High (s k t : ℕ) (w : Word n) := t ≤ ones w s k

theorem high_dep (n s k t : ℕ) : Depends (seg n s k) (High s k t) :=
  fun _ _ e => by unfold High; rw [ones_congr e]

theorem high_up (n s k t : ℕ) : Up (seg n s k) (High s k t) :=
  fun _ _ _ _ e h => le_trans h (step_ones e s k)

theorem short_harris {k : ℕ} (h : k+k ≤ n) (t : ℕ) :
    prob (fun w : Word n => Normal w ∧ High (n-k) k t w) ≤
      prob (n := n) Normal * prob (n := n) (High (n-k) k t) :=
  harris (normal_down h) (high_up n (n-k) k t) (high_dep n (n-k) k t)

end
end PN
