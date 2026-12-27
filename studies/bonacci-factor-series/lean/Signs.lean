import Denominator

/-!
An arithmetic fact replacing root estimates.
Every integer series with polynomial D-multiple eventually has one weak sign.
-/

namespace Bonacci

def Above (v : Series) : Prop := ∃ a, ∀ n, a ≤ n → 0 ≤ v n

theorem record_high {v : Series} {w a n : Nat} (hw : 0 < w) (ha : 0 < a)
    (hd : ∀ i, a ≤ i → v (i+1) = 2 * v i - v (i-w))
    (hn : a ≤ n) (hp : 0 ≤ v n) (hm : ∀ i, n-w ≤ i → i < n → v i ≤ v n) : Above v := by
  have step : ∀ j, n ≤ j → 0 ≤ v j ∧ ∀ i, j-w ≤ i → i < j → v i ≤ v j := by
    intro j hj
    induction hj with
    | refl => exact ⟨hp, hm⟩
    | @step j hj ih =>
      change n ≤ j at hj
      change 0 ≤ v (j+1) ∧ ∀ i, j+1-w ≤ i → i < j+1 → v i ≤ v (j+1)
      have he := hd j (by omega)
      have hl := ih.2 (j-w) (by omega) (by omega)
      constructor
      · omega
      · intro i hi hij
        by_cases h : i = j
        · subst i; omega
        · have := ih.2 i (by omega) (by omega)
          omega
  exact ⟨n, fun j hj => (step j hj).1⟩

theorem prefix_bound (v : Series) (a : Nat) : ∃ m : Nat, ∀ n, n < a → v n ≤ (m : Int) := by
  induction a with
  | zero => exact ⟨0, by omega⟩
  | succ a ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (v a).toNat, fun n hn => ?_⟩
    by_cases h : n = a
    · subst n; omega
    · have := hm n (by omega)
      omega

theorem sign_dichotomy {v : Series} {w a : Nat} (hw : 0 < w) (ha : 0 < a)
    (hd : ∀ i, a ≤ i → v (i+1) = 2 * v i - v (i-w)) :
    Above v ∨ Above (scale (-1) v) := by
  by_cases h : Above v
  · exact Or.inl h
  right
  have lower : ∀ n, a ≤ n → ∀ m : Int, 0 ≤ m →
      (∀ i, n-w ≤ i → i < n → v i ≤ m) → v n < m := by
    intro n hn m hm hb
    apply Int.lt_of_not_ge
    intro he
    exact h (record_high hw ha hd hn (by omega) (fun i hi hj => Int.le_trans (hb i hi hj) he))
  obtain ⟨m, hm⟩ := prefix_bound v a
  have hglobal : ∀ n, v n ≤ (m : Int) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < a
      · exact hm n hn
      exact Int.le_of_lt (lower n (by omega) m (by omega) fun i _ hi => ih i hi)
  have eliminate : ∀ d : Nat, ∀ b, a ≤ b →
      (∀ n, b ≤ n → v n ≤ (d : Int)) → Above (scale (-1) v) := by
    intro d
    induction d with
    | zero =>
      intro b _ hb
      refine ⟨b, fun n hn => ?_⟩
      specialize hb n hn
      unfold scale
      omega
    | succ d ih =>
      intro b hb he
      refine ih (b+w) (by omega) (fun n hn => ?_)
      have := lower n (by omega) (↑(d+1 : Nat)) (by omega)
        (fun i hi _ => he i (by omega))
      omega
  exact eliminate m a (by omega) (fun n _ => hglobal n)

theorem eventual_sign {k : Nat} (hk : 2 ≤ k) {v : Series} (h : Poly (D k ⊛ v)) :
    Above v ∨ Above (scale (-1) v) := by
  obtain ⟨b, hb⟩ := h
  apply sign_dichotomy (a := b+k) (w := k-1) (by omega) (by omega)
  intro n hn
  have ht := hb (n+1) (by omega)
  rw [D_diff hk, hb n (by omega)] at ht
  simp only [delay, show ¬ n < k-1 by omega, ite_false] at ht
  omega

theorem conv_nonneg_at {p v : Series} {n : Nat}
    (h : ∀ i j, i+j = n → 0 ≤ p i * v j) : 0 ≤ (p ⊛ v) n := by
  induction n generalizing p with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [conv_left]
    have ha := h 0 (n+1) (by omega)
    have hb := ih (p := tail p) (fun i j hij => h (i+1) j (by omega))
    omega

theorem conv_vanish_at {p v : Series} {n : Nat}
    (h : ∀ i j, i+j = n → 0 ≤ p i * v j)
    (he : (p ⊛ v) n = 0) : ∀ i j, i+j = n → p i * v j = 0 := by
  induction n generalizing p with
  | zero =>
    intro i j hij
    simpa [show i = 0 by omega, show j = 0 by omega, conv_zero] using he
  | succ n ih =>
    have ht : ∀ i j, i+j = n → 0 ≤ tail p i * v j :=
      fun i j hij => h (i+1) j (by omega)
    have ha := h 0 (n+1) (by omega)
    have hb := conv_nonneg_at ht
    rw [conv_left] at he
    intro i j hij
    cases i with
    | zero => rw [show j=n+1 by omega]; omega
    | succ i => exact ih ht (by omega) i j (by omega)

theorem strip_positive {p v : Series} (hp : Poly p) (hn : ∀ i, 0 ≤ p i)
    (hne : ∃ i, p i ≠ 0) (hv : Above v) (he : Poly (p ⊛ v)) : Poly v := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨r, hr⟩ := hne
  obtain ⟨a, ha⟩ := hv
  obtain ⟨c, hc⟩ := he
  refine ⟨a+b+c, fun n h => ?_⟩
  have hnn : ∀ i j, i+j = r+n → 0 ≤ p i * v j := by
    intro i j hij
    by_cases hi : b < i
    · simp [hb i hi]
    exact Int.mul_nonneg (hn i) (ha j (by omega))
  exact (Int.mul_eq_zero.mp (conv_vanish_at hnn (hc (r+n) (by omega)) r n rfl)).resolve_left hr

theorem positive_detects {k : Nat} (hk : 2 ≤ k) {p v : Series}
    (hp : Poly p) (hn : ∀ i, 0 ≤ p i) (hne : ∃ i, p i ≠ 0)
    (hd : Poly (D k ⊛ v)) (he : Poly (p ⊛ v)) : Poly v := by
  rcases eventual_sign hk hd with ha | ha
  · exact strip_positive hp hn hne ha he
  have h : Poly (p ⊛ scale (-1) v) := by
    rw [conv_comm, conv_scale, conv_comm v]
    obtain ⟨m, hm⟩ := he
    exact ⟨m, fun n h => by simp [scale, hm n h]⟩
  obtain ⟨m, hm⟩ := strip_positive hp hn hne ha h
  exact ⟨m, fun n h => by simpa [scale] using hm n h⟩

end Bonacci
