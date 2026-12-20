import Five.Image

namespace Five.Image
open LimitWords
variable {c : Code} (v : Image c)

theorem strict {n m : Nat} (h : n < m) : v.start n < v.start m := by
  have e := v.mono (show n+1 ≤ m by omega)
  rw [start] at e
  have := v.size n
  have hp := v.checked.high
  omega

theorem unique {n m : Nat} (h : v.start n = v.start m) : n = m := by
  by_cases e : n < m
  · have := v.strict e; omega
  by_cases e' : m < n
  · have := v.strict e'; omega
  omega

/-- A marker at a known boundary recovers the label at the other one. -/
theorem atBoundary {n m p : Nat} (eq : v.start n+p = v.start m)
    (rep : ∀ d, d < c.H → v.output (v.start n+d) = v.output (v.start n+p+d)) :
    v.input n = v.input m := by
  obtain ⟨j,h,ej⟩ := v.align n 0 p (by decide) (by simpa [markAt] using rep)
  rw [v.unique (eq.symm.trans ej)]
  exact h

/-- No repeat of length r at displacement p with 4r ≥ p can start
anywhere if p is at least eight marker lengths. -/
theorem long (i p r : Nat) (high : 8*c.H ≤ p) (big : p ≤ 4*r)
    (rep : ∀ t, t < r → v.output (i+t) = v.output (i+p+t)) : False := by
  have pos := v.checked.high
  have remap (a : Nat) (lo : i ≤ a) (hi : a+c.H ≤ i+r) :
      ∀ t, t < c.H → v.output (a+t) = v.output (a+p+t) := by
    intro t ht
    have e := rep (a+t-i) (by omega)
    rwa [show i+(a+t-i) = a+t by omega, show i+p+(a+t-i) = a+p+t by omega] at e
  obtain ⟨n,j,hj,lo,hi⟩ := v.nearby i
  obtain ⟨m,he,bound⟩ := v.align n j p hj (remap _ lo (by omega))
  have gt : n < m := by
    apply Nat.lt_of_not_ge
    intro h
    have := v.mono h
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt gt)
  have sep := v.distance n d
  have capD := cap_le 5 d
  have repeatInput (k : Nat) (hk : k ≤ d/5) :
      v.input (n+k) = v.input (n+d+k) ∧ v.start (n+k)+p = v.start (n+d+k) := by
    induction k with
    | zero => exact ⟨he,bound⟩
    | succ k ih =>
      obtain ⟨letter,e⟩ := ih (by omega)
      have next : v.start (n+(k+1)) + p = v.start (n+d+(k+1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc (n+d), start, start]
        have same : v.tile (n+k) = v.tile (n+d+k) := congrArg c.block letter
        rw [same]
        omega
      refine ⟨v.atBoundary next (remap _ ?_ ?_),next⟩
      · have le : markAt (v.tile n) c.H j ≤ (v.tile n).len-c.H := Nat.min_le_right _ _
        have sz := v.size n
        have monotone := v.mono (show n+1 ≤ n+(k+1) by omega)
        rw [start] at monotone
        omega
      · have dist := v.distance n (k+1)
        have count := Nat.mul_le_mul_right c.H (show 5*(k+1) ≤ d by omega)
        rw [Nat.mul_assoc] at count
        have positive := Nat.mul_le_mul_right c.H (show 1 ≤ k+1 by omega)
        rw [Nat.one_mul] at positive
        omega
  apply v.safe n d (by omega)
  intro k hk
  change k < cap 5 d + 1 at hk
  exact (repeatInput k (by omega)).1

end Five.Image
