import Boundary
import Minimal

/-! Eliminate all but two levels of the shift tower. -/

namespace Bonacci

def raised (k : Nat) (b : Word) (j : Nat) : Word := lift (j*k) b

def tower (k : Nat) (b : Word) (j : Nat) : Series := counts k (raised k b j)

def Low (k : Nat) (b : Word) : Prop := ∃ x, x ∈ b ∧ x < k

theorem low_ne {k : Nat} {b : Word} (h : Low k b) : b ≠ [] := by
  obtain ⟨x, hx, _⟩ := h
  intro he
  simp [he] at hx

theorem raised_zero (k : Nat) (b : Word) : raised k b 0 = b := by simp [raised, lift_zero]

theorem raised_succ (k : Nat) (b : Word) (j : Nat) :
    raised k b (j+1) = lift k (raised k b j) := by rw [raised, Nat.succ_mul, lift_add]; rfl

theorem raised_ne (k j : Nat) {b : Word} (hb : b ≠ []) : raised k b j ≠ [] := lift_ne _ hb

theorem tower_zero (k : Nat) (b : Word) : tower k b 0 = counts k b := by
  rw [tower, raised_zero]

theorem tower_one (k : Nat) (b : Word) : tower k b 1 = counts k (lift k b) := by
  rw [tower, raised_succ, raised_zero]

theorem tower_step {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) (j : Nat) :
    D k ⊛ tower k b (j+2) = delay k (tower k b (j+1)) := by
  unfold tower
  rw [raised_succ k b (j+1)]
  apply count_lift_high hk (raised_ne k _ hb)
  intro x hx
  rw [raised_succ] at hx
  obtain ⟨a, _, ha⟩ := lift_mem.mp hx
  omega

/-- The two nonzero candidates for coefficients of z in the bivariate numerator. -/
def seeds (k : Nat) (b : Word) : Nat → Series
  | 0 => defect k b
  | 1 => defect k (lift k b)
  | _+2 => fun _ => 0

def previous (k : Nat) (b : Word) : Nat → Series
  | 0 => fun _ => 0
  | j+1 => delay k (tower k b j)

theorem bivariate {k : Nat} (hk : 2 ≤ k) {b : Word} (h : Low k b) (j : Nat) :
    D k ⊛ tower k b j = plus (seeds k b j) (previous k b j) := by
  match j with
  | 0 =>
    obtain ⟨x, hx, ht⟩ := h
    rw [tower_zero, count_low hx ht]
    funext n
    simp [plus, seeds, previous]
  | 1 => rw [tower_one, count_lift, seeds, previous, tower_zero]
  | j+2 =>
    rw [tower_step hk (low_ne h)]
    funext n
    simp [plus, seeds, previous]

def numerator (k : Nat) (b : Word) : Series :=
  plus (D k ⊛ defect k (lift k b)) (delay k (defect k b))

theorem tower_formula {k : Nat} (hk : 2 ≤ k) {b : Word} (h : Low k b) (j : Nat) :
    power (D k) (j+2) ⊛ tower k b (j+1) = delay (j*k) (numerator k b) := by
  induction j with
  | zero =>
    obtain ⟨x, hx, ht⟩ := h
    rw [power, power, power, conv_unit, conv_assoc, tower_one, count_lift, conv_comm (D k),
      conv_plus, conv_delay, conv_comm (counts _ _), count_low hx ht, Nat.zero_mul, delay_zero,
      conv_comm (defect _ _)]
    rfl
  | succ j ih =>
    rw [power, conv_assoc, tower_step hk (low_ne h), delay_conv, ih, ← delay_add,
      Nat.succ_mul, Nat.add_comm k]

theorem numerator_bound {k M : Nat} {b : Word} (hk : 2 ≤ k) (hm : ∀ x ∈ b, x ≤ M) :
    Bound (numerator k b) (M+3*k-2) := by
  have hl : ∀ x ∈ lift k b, x ≤ M+k := by
    intro x hx
    obtain ⟨a, ha, he⟩ := lift_mem.mp hx
    have := hm a ha
    omega
  have ht := bound_plus (bound_conv (D_degree hk).1 (defect_bound hk hl))
    (bound_delay (defect_bound hk hm) k)
  exact fun n hn => ht n (by omega)

theorem zero_down {k L : Nat} {b : Word} (hk : 2 ≤ k)
    (hz : ∀ n, n < L+k → counts k (lift k b) n = 0) :
    ∀ n, n < L → counts k b n = 0 := by
  intro n hn
  have ht := D_initial hk hz (n+k) (by omega)
  rw [count_lift, plus, delay_at] at ht
  have ha := defect_nonneg hk (lift k b) (n+k)
  have hb : 0 ≤ counts k b n := occ_nonneg _ _
  omega

theorem appears_up {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (h : Appears k b) : Appears k (lift k b) := by
  obtain ⟨n, hn⟩ := (occurs_iff hb).mp h
  apply (occurs_iff (lift_ne k hb)).mpr
  apply Classical.byContradiction
  intro he
  apply hn
  exact zero_down (L := n+1) hk (fun i _ => by
    apply Classical.byContradiction
    intro h'
    exact he ⟨i, h'⟩) n (by omega)

theorem appears_level {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) (j : Nat) :
    Appears k (raised k b (j+1)) ↔ Appears k (lift k b) := by
  induction j with
  | zero => rw [raised_succ, raised_zero]
  | succ j ih =>
    rw [← ih]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := (occurs_iff (raised_ne k _ hb)).mp h
      apply (occurs_iff (raised_ne k _ hb)).mpr
      apply Classical.byContradiction
      intro he
      have hz : ∀ i, tower k b (j+1) i = 0 := by
        intro i
        apply Classical.byContradiction
        intro h'
        exact he ⟨i, h'⟩
      apply hn
      apply D_clear hk (f := tower k b (j+2)) _ n
      rw [tower_step hk hb]
      intro i
      simp [delay, hz]
    · rw [raised_succ k b (j+1)]
      exact appears_up hk (raised_ne k _ hb) h

theorem tower_full {k : Nat} (hk : 2 ≤ k) {b : Word} (h : Low k b)
    (ha : Appears k b) (j : Nat) : Top k (tower k b j) (j+1) := by
  have hb := low_ne h
  induction j with
  | zero =>
    obtain ⟨x, hx, ht⟩ := h
    rw [tower_zero]
    apply top_base hk _ _ ((occurs_iff hb).mp ha)
    · rw [count_low hx ht]; exact defect_poly hk hb
    · rw [count_low hx ht]; exact defect_nonneg hk _
  | succ j ih =>
    unfold tower at *
    rw [raised_succ]
    exact top_step hk ih (defect_poly hk (lift_ne k (raised_ne k j hb))) (count_lift k _)

theorem tower_reduced {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : ¬ Appears k b) (hl : Appears k (lift k b)) (j : Nat) :
    Top k (tower k b (j+1)) (j+1) := by
  have hz : ∀ i, counts k b i = 0 := by
    intro i
    apply Classical.byContradiction
    intro h
    exact ha ((occurs_iff hb).mpr ⟨i, h⟩)
  induction j with
  | zero =>
    rw [tower_one]
    have he : D k ⊛ counts k (lift k b) = defect k (lift k b) := by
      rw [count_lift]
      funext n
      simp [plus, delay, hz]
    apply top_base hk _ _ ((occurs_iff (lift_ne k hb)).mp hl)
    · rw [he]; exact defect_poly hk (lift_ne k hb)
    · rw [he]; exact defect_nonneg hk _
  | succ j ih =>
    unfold tower at *
    rw [raised_succ k b (j+1)]
    exact top_step hk ih (defect_poly hk (lift_ne k (raised_ne k _ hb))) (count_lift k _)

end Bonacci
