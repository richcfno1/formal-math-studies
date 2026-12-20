import Blocks

namespace Reversal

theorem source_square {L : Layout} {u : ℕ → Fin 3} {x d m q r : ℕ}
    (h : Copy (code L u) x d m) (eq : m + width L = d + 3)
    (hr : r+3 ≤ width L) (hd : d = width L*q+r) :
    ∃ i : ℕ, ∀ j < q, u (i+j) = u (i+q+j) := by
  obtain ⟨i,t,e,ht⟩ : ∃ i t : ℕ, x=t+width L*i ∧ t<width L :=
    ⟨_,_,(Nat.mod_add_div x (width L)).symm,Nat.mod_lt x (pos L)⟩
  have mul (j : ℕ) (hj : j < q) : width L*j+width L ≤ width L*q := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  by_cases small : t+r < width L
  · refine ⟨i,fun j hj => ?_⟩
    rw [show i+q+j=i+j+q by omega]
    have bound := mul j hj
    by_cases zero : j=0
    · subst j
      exact first_read h hd i t e small (by omega)
    have step := Nat.mul_le_mul_left (width L) (show 1≤j by omega)
    rw [Nat.mul_one] at step
    apply prefix_read h hd hr <;> rw [Nat.mul_add] <;> omega
  refine ⟨i+1,fun j hj => ?_⟩
  rw [show i+1+q+j=i+1+j+q by omega]
  have bound := mul j hj
  apply prefix_read h hd hr <;> rw [Nat.mul_add,Nat.mul_succ] <;> omega

/-- No repeated nonempty factor with a gap of precisely the specified size. -/
def GapFree (w : ℕ → Fin 5) (k : ℕ) : Prop :=
  ∀ x m : ℕ, 0 < m → Copy w x (m+k) m → False

theorem transfer (L : Layout) {u : ℕ → Fin 3} (hs : SquareFree u) {k : ℕ}
    (hk : width L=k+3) : GapFree (code L u) k := by
  intro x m hm h
  have eq : m + width L = m+k+3 := by omega
  obtain ⟨q,r,hq,hr,hd⟩ := split_shift h eq hm
  obtain ⟨i,rep⟩ := source_square h eq hr hd
  exact hs i q hq rep

end Reversal
