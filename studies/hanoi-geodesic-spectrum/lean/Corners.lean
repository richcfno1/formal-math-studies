import Moves

/-!
The corner function is a distance certificate. It is Lipschitz on each
legal move, and a recursive legal walk attains it at every state.
-/

namespace DiskMetric

variable {l : List ℕ} {x y : State l} {a i w : ℕ} {p q : Peg}

theorem tower_corner (l : List ℕ) (p q : Peg) :
    corner l (tower l p) q = if p = q then 0 else cap l := by
  induction l generalizing p q with
  | nil => simp [corner,cap]
  | cons w l ih =>
    by_cases h : p = q
    · simp [tower,corner,h,ih]
    · simp [tower,corner,ih,h,third_left h,digit,cap]

theorem top_lipschitz (w : ℕ) (l : List ℕ) (h : p ≠ q) (r : Peg) :
    corner (w :: l) (p,tower l (third p q)) r ≤
      w + corner (w :: l) (q,tower l (third p q)) r := by
  by_cases hp : p = r
  · subst r
    simp [corner,tower_corner,third_swap p q,h.symm,third_right h.symm,digit]
    omega
  by_cases hq : q = r
  · subst r
    simp [corner,tower_corner,h,third_right h,digit]
  have ha : third p q ≠ third q r := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> first | decide | contradiction
  simp [corner,hp,hq,tower_corner,ha,digit]
  split <;> omega

theorem move_bound (h : Move l x y a i) (r : Peg) :
    corner l x r ≤ a + corner l y r := by
  induction l generalizing a i r with
  | nil => contradiction
  | cons w l ih =>
    obtain ⟨p,x⟩ := x
    obtain ⟨q,y⟩ := y
    rw [Move] at h
    rcases h with ⟨rfl,_,j,hj⟩ | ⟨hn,_,rfl,hx,hy⟩
    · rw [corner,corner]
      split
      · exact ih hj _
      · have := ih hj (third p r)
        omega
    · subst y
      subst x
      exact top_lipschitz _ l hn r

theorem corner_lower (h : Walk l x y a i) (r : Peg) :
    corner l x r ≤ a + corner l y r := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    have := move_bound e r
    omega

theorem to_corner_lower (h : Walk l x (tower l p) a i) :
    corner l x p ≤ a := by
  simpa [tower_corner] using corner_lower h p

theorem from_corner_lower (h : Walk l (tower l p) y a i) :
    corner l y p ≤ a := to_corner_lower (reverse_walk h)

/-- The recursively assembled path has no unnecessary largest-disc moves. -/
theorem to_corner (l : List ℕ) (x : State l) (p : Peg) :
    ∃ i, Walk l x (tower l p) (corner l x p) i := by
  induction l generalizing p with
  | nil =>
    change Unit at x
    cases x
    exact ⟨0,Walk.nil _⟩
  | cons w l ih =>
    obtain ⟨q,x⟩ := x
    rw [tower,corner]
    by_cases he : q = p
    · subst q
      rw [ite_eq_left rfl]
      obtain ⟨_,hw⟩ := ih x p
      exact ⟨_,lift_walk w p hw⟩
    · rw [ite_eq_right he]
      obtain ⟨_,hx⟩ := ih x (third q p)
      obtain ⟨_,ht⟩ := ih (tower l (third q p)) p
      rw [tower_corner,ite_eq_right (third_right he)] at ht
      have h := concat (concat (lift_walk w q hx) (switch w l he)) (lift_walk w p ht)
      rw [show digit w l + corner l x (third q p) =
        corner l x (third q p) + w + cap l by unfold digit; omega]
      exact ⟨_,h⟩

theorem corner_optimal (l : List ℕ) (x : State l) (p : Peg) :
    ∃ i, Optimal l x (tower l p) (corner l x p) i := by
  obtain ⟨i,h⟩ := to_corner l x p
  exact ⟨i,h,fun _ _ => to_corner_lower⟩

end DiskMetric
