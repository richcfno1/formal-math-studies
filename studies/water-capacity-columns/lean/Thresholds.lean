import Recurrence
import Signs

namespace Water
open Finset
noncomputable section
variable {m N d : ℕ} {w : Weight (N+1) m}

def tail_profile (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (h : 0 < d) :
    Profile N (tail w d) where
  a := A w d
  c := (∑ f, w f) + A w d N 0
  base := tail_identity e h
  split := fun _ _ p => recurrence e d p
  nonneg := fun _ _ _ => mass_nonneg a _

theorem tail_signs (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (h : 0 < d) :
    Signs N (tail w d) :=
  (tail_profile e a h).signs

theorem strict_tail (e : Exchangeable w) (a : ∀ f, 0 < w f) (h : 0 < d) (l : d < m) :
    StrictSigns N (tail w d) :=
  (tail_profile e (fun f => (a f).le) h).strict (fun _ _ p => pattern_pos a h l p)

/-- The odd difference at the left is a sum of masses with k+1 walls. -/
theorem odd_gap {F : ℕ → ℝ} (P : Profile N F) {i k : ℕ} (p : 2*i+(2*k+1) ≤ N) :
    delta F (2*k+1) i = ∑ r ∈ range (N-(2*i+(2*k+1))), P.a (i+r) (2*k+2) := by
  rw [P.odd_formula (by omega)]
  have t := Finset.sum_range_sub' (fun j => P.a (i+j) (2*k+1)) (N-(2*i+(2*k+1)))
  rw [Nat.add_zero,show i+(N-(2*i+(2*k+1))) = N-(i+(2*k+1)) by omega] at t
  simp only [Nat.add_zero] at t
  rw [← t]
  apply sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [P.split (i+j) (2*k+1) (by omega),←Nat.add_assoc i j 1]
  ring

end
end Water
