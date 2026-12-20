import Sharp

namespace Water
variable {N i j m : ℕ} {F : ℕ → ℝ}

theorem Signs.nondecreasing (b : Signs N F) (p : i ≤ j) (q : 2*j ≤ N) :
    F i ≤ F j := by
  induction j, p using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (sub_nonneg.mp ((b.2.2 j 0 (by omega)).1 (by omega)))

theorem Signs.reduce (b : Signs N F) (p : i ≤ N) :
    F i = F (min i (N-i)) := by
  by_cases u : i ≤ N-i
  · rw [min_eq_left u]
  rw [min_eq_right (by omega)]
  exact b.1 i p

def Peak (N : ℕ) (F : ℕ → ℝ) (i : ℕ) := ∀ j, j ≤ N → F j ≤ F i

variable {w : Weight (N+1) m} {u : ℕ → ℝ}

def Active (w : Weight (N+1) m) (u : ℕ → ℝ) (r : ℕ) :=
  ∃ q, Possible w u q ∧ 2 ≤ q ∧ r+q ≤ N

theorem closer (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (l : Monotone u)
    (p : i < j) (q : 2*j ≤ N) :
    transform w u i < transform w u j ↔ Active w u i := by
  have b := transform_signs e a l
  induction j, p using Nat.le_induction with
  | base => exact rise e a l (by omega)
  | succ j h ih =>
    constructor
    · intro t
      by_cases z : transform w u i < transform w u j
      · exact (ih (by omega)).mp z
      have y := lt_of_le_of_lt (le_of_not_gt z) t
      obtain ⟨k,v,x,s⟩ := (rise e a l (by omega)).mp y
      exact ⟨k,v,x,by omega⟩
    · intro t
      exact ((ih (by omega)).mpr t).trans_le (b.nondecreasing (by omega) q)

theorem peak_iff (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (l : Monotone u)
    (p : i ≤ N) :
    Peak N (transform w u) i ↔
      N ≤ 2*min i (N-i)+1 ∨ ¬Active w u (min i (N-i)) := by
  have b := transform_signs e a l
  let r := min i (N-i)
  have s : 2*r ≤ N := by unfold r; omega
  constructor
  · intro z
    by_cases v : N ≤ 2*r+1
    · exact .inl v
    right
    intro t
    have g := z (r+1) (by omega)
    rw [b.reduce p] at g
    exact ((rise (i := r) e a l (by omega)).mpr t).not_ge g
  · intro h j q
    rw [b.reduce p,b.reduce q]
    have v : 2*min j (N-j) ≤ N := by omega
    by_cases y : min j (N-j) ≤ r
    · exact b.nondecreasing y s
    · apply le_of_not_gt
      intro t
      have g := (closer (i := r) e a l (by omega) v).mp t
      exact h.elim (fun _ => by unfold r at *; omega) (fun z => z g)

end Water
