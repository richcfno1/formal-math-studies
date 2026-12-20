import Crucial.Words

namespace Crucial

variable {n k p i : Nat} {w : Word n} {x y : Fin n}

theorem freq_reverse (h : i+p ≤ w.length) (a : Fin n) :
    freq w.reverse i p a = freq w (w.length-i-p) p a := by
  unfold freq
  rw [List.drop_reverse, List.take_reverse, List.count_reverse, List.length_take,
    Nat.min_eq_left (by omega), List.drop_take, show w.length-i-(w.length-i-p) = p by omega]

theorem Run.rev (h : Run w k i p) : Run w.reverse k (w.length-(i+k*p)) p := by
  obtain ⟨hp,hlen,he⟩ := h
  refine ⟨hp, by rw [List.length_reverse]; omega, ?_⟩
  have block (t : Nat) (ht : t < k) (a : Fin n) :
      freq w.reverse (w.length-(i+k*p)+t*p) p a = freq w i p a := by
    have le := Nat.mul_le_mul_right p (show t+1 ≤ k by omega)
    rw [Nat.succ_mul] at le
    rw [freq_reverse (by omega), ← he (k-(t+1)) (by omega) a,
      Nat.sub_mul, Nat.succ_mul]
    congr 1
    omega
  intro t ht a
  have f := block 0 (by omega) a
  rw [Nat.zero_mul, Nat.add_zero] at f
  exact (block t ht a).trans f.symm

theorem free_forward : Free w k ↔ ∀ i p, ¬ Run w k i p := by
  constructor
  · exact fun h _ _ g => h _ _ g.rev
  · intro h u q g
    have m := g.rev
    rw [List.reverse_reverse] at m
    exact h _ _ m

theorem completion_forward : Completion w k x p ↔
    ∃ i, i + k*p = w.length + 1 ∧ Run (w ++ [x]) k i p := by
  constructor
  · intro h
    have le := h.2.1
    simp at le
    have m := Run.rev h
    simp only [List.reverse_cons, List.reverse_reverse, List.length_cons,
      List.length_reverse] at m
    exact ⟨_, by omega, m⟩
  · rintro ⟨j,hj,h⟩
    have m := h.rev
    simpa [Completion,hj] using m

/-- Distinct letters cannot give the same completion width. -/
theorem exclusive (hk : 2 ≤ k) (g : Completion w k x p) (h : Completion w k y p) :
    x = y := by
  have T := (cumulative.mp g).2.2 k (by omega) x
  have U := (cumulative.mp h).2.2 k (by omega) x
  have pos := Nat.mul_pos (show 0 < k by omega) g.1
  apply Classical.byContradiction
  intro ne
  have ne' : y ≠ x := Ne.symm ne
  have ax : freq (x :: w.reverse) 0 (k*p) x = freq (y :: w.reverse) 0 (k*p) x + 1 := by
    generalize hp : k*p = z at *
    cases z with
    | zero => omega
    | succ z => simp [freq, ne']
  rw [T, U] at ax
  have d := Nat.mul_le_mul_left k (show freq (y :: w.reverse) 0 p x + 1 ≤
      freq (x :: w.reverse) 0 p x from
    Nat.lt_of_not_ge fun g' => by
      have h' := Nat.mul_le_mul_left k g'
      omega)
  rw [Nat.mul_add, Nat.mul_one] at d
  omega

end Crucial
