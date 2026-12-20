import Std

/-! The permitted overlap for a displacement p. Only p = a may attain
the ratio 1/a. For p a larger multiple of a, subtract one comparison. -/
namespace LimitWords

def cap (a p : Nat) : Nat :=
  if p % a = 0 ∧ p ≠ a then p/a - 1 else p/a

theorem cap_le (a p : Nat) : cap a p ≤ p/a := by
  unfold cap
  split
  · exact Nat.sub_le _ _
  · exact Nat.le_refl _

theorem div_le (a p : Nat) : p/a ≤ cap a p + 1 := by
  unfold cap
  split <;> omega

theorem cap_off {a d v : Nat} (hv : 0 < v) (va : v < a) :
    cap a (a*d+v) = d := by
  unfold cap
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt va, Nat.mul_add_div (by omega : 0 < a),
    Nat.div_eq_of_lt va]
  simp [Nat.ne_of_gt hv]

theorem cap_multiple {a d : Nat} (ha : 0 < a) (hd : 0 < d) :
    cap a (a*d) + 1 = max 2 d := by
  unfold cap
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ ha]
  have eq : a*d = a ↔ d = 1 := by
    constructor
    · intro e
      exact Nat.eq_of_mul_eq_mul_left ha (e.trans (Nat.mul_one a).symm)
    · intro e
      rw [e,Nat.mul_one]
  split <;> omega

theorem allowed {a p t : Nat} (ha : 0 < a) (hp : 0 < p) :
    t ≤ cap a p ↔ a*t ≤ p ∧ (a*t = p → p = a) := by
  have hle : t ≤ p/a ↔ a*t ≤ p := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
  have e := Nat.div_add_mod p a
  have hlt := Nat.mod_lt p ha
  unfold cap
  split
  · rename_i h
    have e' : a*(p/a) = p := by omega
    have pos : 0 < p/a := Nat.pos_of_ne_zero (fun z => by
      rw [z,Nat.mul_zero] at e'
      omega)
    have ht : t < p/a ↔ a*t < p := by
      rw [← Nat.mul_lt_mul_left ha (b:=t) (c:=p/a), e']
    omega
  · rename_i h
    rw [hle]
    constructor
    · intro le
      refine ⟨le,?_⟩
      intro eq
      have : p % a = 0 := by rw [← eq, Nat.mul_mod_right]
      omega
    · exact And.left

def Circles (n : Nat) : Prop :=
  ∀ N : Nat, ∃ m, N ≤ m ∧ ∃ w : Nat → Fin n, (∀ i, w (i+m) = w i) ∧
    ∀ i p, 0 < p → p < m → ¬ (∀ j, j < cap (n-1) p + 1 → w (i+j) = w (i+p+j))

end LimitWords
