import Gap

namespace Reversal

variable {L : Layout} {u : ℕ → Fin 3} {x d m q r : ℕ}

theorem local_read (h : Copy (code L u) x d m)
    (hd : d = width L*q+r) {j t z : ℕ}
    (ht : t+r+z ≤ width L) (lo : x ≤ t+width L*j) (hi : t+width L*j+z ≤ x+m)
    (hz : 3 ≤ z) (cover : 4 ≤ z ∨ t = 0 ∨ t+r+3 = width L ∨ r = 0) :
    u j = u (j+q) := by
  refine decode (L := L) (p := t) (q := t+r) hz ?_ (by omega)
  intro b hb
  have f := h (t+b+width L*j) (by omega) (by omega)
  rw [show t+b+width L*j+d=t+r+b+width L*(j+q) by rw [Nat.mul_add]; omega,
    at_block L u _ (by omega),at_block L u _ (by omega)] at f
  exact f

theorem marker (h : Copy (code L u) x d m)
    (hd : d = width L*q+r) (j : ℕ) (a : ℕ) (ha : 0 < a)
    (hr : a+r=width L) (rp : 0 < r)
    (lo : x ≤ a+width L*j) (hi : width L + width L*j < x+m) :
    slot L (a-1) = slot L (width L-1) := by
  have sa := residue h lo (by omega)
  rw [show a+width L*j+d=0+width L*(j+q+1) by rw [Nat.mul_succ,Nat.mul_add]; omega,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show a<width L by omega),
      Nat.zero_mod,slot_first] at sa
  have sr := residue h (by omega) hi
  rw [show width L+width L*j+d=r+width L*(j+q+1) by rw [Nat.mul_succ,Nat.mul_add]; omega,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_self,slot_first,
      Nat.mod_eq_of_lt (show r<width L by omega)] at sr
  unfold Matches at sa sr
  exact cut_equal L ha rp hr (by omega) (by omega)

theorem first_read (h : Copy (code L u) x d m)
    (hd : d = width L*q+r) (j t : ℕ) (e : x=t+width L*j)
    (ht : t+r < width L) (hm : r+3 ≤ m) : u j = u (j+q) := by
  by_cases lt : t+r+3 ≤ width L
  · exact local_read (j := j) (t := t) (z := min (width L-(t+r)) m) h hd
      (by omega) (by omega) (by omega) (by omega) (by omega)
  let a := width L-r
  have ha : 0 < a := by unfold a; omega
  have hr : a+r = width L := by unfold a; omega
  have he : slot L (a-1) = slot L (width L-1) := by
    by_cases rp : 0 < r
    · exact marker h hd j a ha hr rp (by omega) (by omega)
    rw [show a=width L by omega]
  have f := h (a-1+width L*j) (by omega) (by omega)
  rw [show a-1+width L*j+d=width L-1+width L*(j+q) by rw [Nat.mul_add]; omega,
      at_block L u _ (by omega),at_block L u _ (by omega),he] at f
  exact same (slot_last L) f

theorem prefix_read (h : Copy (code L u) x d m)
    (hd : d = width L*q+r) (hr : r+3 ≤ width L)
    {j : ℕ} (lo : x ≤ width L*j) (hi : width L*j+3 ≤ x+m) : u j = u (j+q) :=
  local_read (j := j) (t := 0) (z := 3) h hd (by omega) (by omega) (by omega)
    (by decide) (by omega)

end Reversal
