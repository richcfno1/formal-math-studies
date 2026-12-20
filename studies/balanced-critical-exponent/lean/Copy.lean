import Palette

namespace Balance

open Finset
open scoped Classical
noncomputable section

/-- A displacement belongs to a single return vector throughout a match. -/
structure Copy (g : Palette) (c : Clock) (i p r : ℕ) : Prop where
  pos : 0 < p
  eqn : Match (g.word c) i p r

namespace Copy

variable {g : Palette} {c : Clock} {i p r : ℕ}
variable (h : Copy g c i p r)
include h

theorem proj (j : ℕ) (hj : j < r) : c.tick (i+j) ↔ c.tick (i+p+j) := by
  have e : g.value c (i+j) = g.value c (i+p+j) := congrArg Fin.val (h.eqn j hj)
  have pos : 0 < g.a := lt_of_lt_of_le (by decide) g.ha
  have := Nat.mod_lt (c.A (i+j)) pos
  have := Nat.mod_lt (c.A (i+p+j)) pos
  unfold Palette.value at e
  split at e <;> split at e <;> first | tauto | omega

theorem count_shift (j : ℕ) (hj : j ≤ r) :
    c.A (i+p+j) = c.A (i+j) + c.da i p ∧
    c.B (i+p+j) = c.B (i+j) + c.db i p := by
  induction j with
  | zero => exact ⟨(c.da_add i p).symm,(c.db_add i p).symm⟩
  | succ j ih =>
    specialize ih (by omega)
    have := h.proj j hj
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have := c.step (i+j)
    have := c.step (i+p+j)
    unfold Clock.tick at *
    omega

theorem phase_shift (j : ℕ) (hj : j ≤ r) :
    c.phase (i+p+j) = c.phase (i+j) + (p - c.da i p * c.y) := by
  unfold Clock.phase
  rw [(h.count_shift j hj).1]
  push_cast
  ring

omit h in
theorem has_A (ha : 0 < c.da i r) : ∃ j < r, c.tick (i+j) := by
  by_contra! bad
  have z (k : ℕ) (hk : k ≤ r) : c.A (i+k) = c.A i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have z := bad k hk
      rw [← Nat.add_assoc,← ih (by omega)]
      exact ((c.step (i+k)).resolve_left (by tauto)).2.1
  unfold Clock.da at ha
  have := z r le_rfl
  omega

theorem rare (ha : 0 < c.da i r) :
    g.a ∣ c.da i p ∧ |(p : ℝ) - c.da i p*c.y| < 1 := by
  obtain ⟨j,hj,h1⟩ := has_A ha
  have h2 := (h.proj j hj).mp h1
  have e : g.value c (i+j) = g.value c (i+p+j) := congrArg Fin.val (h.eqn j hj)
  unfold Palette.value at e
  rw [ite_eq_left h1,ite_eq_left h2,(h.count_shift j hj.le).1] at e
  constructor
  · have z : 0 ≡ c.da i p [MOD g.a] := Nat.ModEq.add_left_cancel' (c.A (i+j)) e
    exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Eq.symm z) (Nat.zero_mod _))
  · have := h.phase_shift j hj.le
    exact abs_lt.mpr ⟨by linarith [(c.phase_bounds (i+j)).2,c.tick_band h2],
      by linarith [(c.phase_bounds (i+p+j)).2,c.tick_band h1]⟩

theorem ordinary (t : ℕ) (ht : t < c.db i r) :
    g.stride (c.B i+t) ∣ c.db i p := by
  have ex (k : ℕ) (hk : c.B i + t < c.B (i+k)) :
      ∃ j < k, c.B (i+j) = c.B i+t ∧ ¬ c.tick (i+j) := by
    induction k with
    | zero => simp at hk
    | succ k ih =>
      rcases lt_or_ge (c.B i+t) (c.B (i+k)) with lo|lo
      · obtain ⟨j,hj,hj'⟩ := ih lo
        exact ⟨j,by omega,hj'⟩
      rw [← Nat.add_assoc] at hk
      rcases c.step (i+k) with ⟨_,e⟩|⟨e,_,w⟩
      · omega
      exact ⟨k,by omega,by omega,e⟩
  obtain ⟨j,hj,z,h1⟩ := ex r (by rw [← c.db_add]; omega)
  have h2 := mt (h.proj j hj).mpr h1
  have e : g.value c (i+j) = g.value c (i+p+j) := congrArg Fin.val (h.eqn j hj)
  unfold Palette.value at e
  rw [ite_eq_right h1,ite_eq_right h2,(h.count_shift j hj.le).2,z] at e
  replace e := Nat.add_left_cancel e
  have t0 := Nat.mod_mod_of_dvd (c.B i+t) (g.stride_even (c.B i+t))
  rw [e,Nat.mod_mod_of_dvd _ (g.stride_even _)] at t0
  rw [g.stride_eq t0] at e
  have z' : 0 ≡ c.db i p [MOD g.stride (c.B i+t)] :=
    Nat.ModEq.add_left_cancel' (c.B i+t) e
  exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Eq.symm z') (Nat.zero_mod _))

theorem both (ht : 2 ≤ c.db i r) : g.M ∣ c.db i p := by
  have z := h.ordinary 0 (by omega)
  have w := h.ordinary 1 ht
  have z' : 2*g.n ∣ c.db i p ∧ 2*(g.n+1) ∣ c.db i p := by
    unfold Palette.stride at z w
    split at z <;> split at w <;> omega
  obtain ⟨k,e⟩ := z'.1
  unfold Palette.M
  rw [e,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_dvd_mul_left
  apply (show g.n.Coprime (g.n+1) by simp [Nat.coprime_self_add_right]).mul_dvd_of_dvd_of_dvd
  · exact dvd_mul_right _ _
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← Nat.mul_assoc]
    exact e ▸ z'.2

theorem pure (ha : c.da i r = 0) :
    |(p : ℝ) - c.da i p*c.y| < c.y - r := by
  have h1 := h.phase_shift r le_rfl
  rw [c.phase_add i r,ha] at h1
  have h2 := c.phase_add i p
  push_cast at h1
  have := c.phase_bounds i
  have := c.phase_bounds (i+p)
  have z := (c.phase_bounds (i+r)).2
  rw [c.phase_add, ha] at z
  push_cast at z
  exact abs_lt.mpr ⟨by linarith, by linarith [(c.phase_bounds (i+p+r)).2]⟩

end Copy

end
end Balance
