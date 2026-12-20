import Decode

namespace Reversal

/-- Equal factors starting at x and x+d of common length m. -/
def Copy (w : ℕ → Fin 5) (x d m : ℕ) : Prop :=
  ∀ i : ℕ, x ≤ i → i < x + m → w i = w (i + d)

theorem residue {L : Layout} {u : ℕ → Fin 3} {x d m : ℕ}
    (h : Copy (code L u) x d m) {i : ℕ} (lo : x ≤ i) (hi : i < x+m) :
    Matches (slot L (i % width L)) (slot L ((i+d) % width L)) :=
  aligned (h i lo hi)

theorem no_close {L : Layout} {u : ℕ → Fin 3} {x d m t a : ℕ}
    (h : Copy (code L u) x d m)
    (e : d+a = width L*t) (ha : 1 ≤ a) (hb : a ≤ 2) (hm : 3 ≤ m+a) : False := by
  have h0 := residue h (le_refl x) (by omega)
  have l := circle L (x+d)
  have r := circle L (x+d+1)
  have eq : (x+d+a)%width L = x%width L := by
    rw [Nat.add_assoc,e,Nat.add_mul_mod_self_left]
  rcases show a=1 ∨ a=2 by omega with h1|h2
  · subst a
    have f := residue h (i := x+1) (by omega) (by omega)
    rw [show x+1+d=x+d+1 by omega,eq] at f
    rw [eq] at l
    have k := circle L x
    unfold Adj at l k
    unfold Matches at h0 f
    omega
  · subst a
    rw [show x+d+1+1=x+d+2 by omega,eq] at r
    unfold Adj at l r
    unfold Matches at h0
    omega

theorem split_shift {L : Layout} {u : ℕ → Fin 3} {x d m : ℕ}
    (h : Copy (code L u) x d m) (eq : m + width L = d + 3) (hm : 0 < m) :
    ∃ q r : ℕ, 0 < q ∧ r+3 ≤ width L ∧ d = width L*q+r := by
  have hn := wide L
  have h3 : 3 ≤ m := by
    by_contra! hsmall
    exact no_close (t := 1) (a := 3-m) h (by rw [Nat.mul_one]; omega)
      (by omega) (by omega) (by omega)
  obtain ⟨q,r,hd,hr⟩ : ∃ q r : ℕ, d = width L*q+r ∧ r < width L :=
    ⟨_,_,(Nat.div_add_mod d (width L)).symm, Nat.mod_lt d (pos L)⟩
  refine ⟨q,r,?_,?_,hd⟩
  · by_contra! bad
    have : q=0 := by omega
    rw [this,Nat.mul_zero] at hd
    omega
  · by_contra! bad
    exact no_close (t := q+1) (a := width L-r) h
      (by rw [Nat.mul_succ]; omega) (by omega) (by omega) (by omega)

end Reversal
