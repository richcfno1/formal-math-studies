import Sharp

/-! Rigidity of the longest transient. -/

namespace Bonacci

/-- Some starting position in u needs a nonempty part of v. -/
def Crosses (b u v : Word) : Prop :=
  ∃ s, s ≠ [] ∧ s <:+ u ∧ b <+: s ++ v ∧ ¬ b <+: s

theorem crossing_iff (b u v : Word) :
    Crosses b u v ↔ occ b u + occ b v < occ b (u ++ v) := by
  induction u with
  | nil => simp [Crosses, occ]; exact fun _ h h' => False.elim (h h')
  | cons a u ih =>
    have hc : Crosses b (a :: u) v ↔
        ((b <+: a :: (u ++ v)) ∧ ¬ b <+: a :: u) ∨ Crosses b u v := by
      constructor
      · rintro ⟨s, hs, ht, h, h'⟩
        rcases List.suffix_cons_iff.mp ht with rfl | ht
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨s, hs, ht, h, h'⟩
      · rintro (⟨h, h'⟩ | ⟨s, hs, ht, h, h'⟩)
        · exact ⟨_, by simp, List.suffix_rfl, h, h'⟩
        · exact ⟨s, hs, List.suffix_cons_iff.mpr (Or.inr ht), h, h'⟩
    rw [hc, ih, List.cons_append, occ]
    conv => rhs; rhs; rw [occ]
    have := occ_append b u v
    by_cases h : b <+: a :: u
    · have ht : b <+: a :: (u ++ v) := List.prefix_append_of_prefix h
      simp [h, ht]
      omega
    · by_cases ht : b <+: a :: (u ++ v) <;> simp [h, ht] <;> omega

def joinCount (k r : Nat) (b : Word) : Int :=
  occ b (word k r ++ lift k (word k (r-1))) -
    occ b (word k r) - occ b (lift k (word k (r-1)))

theorem last_only {k r : Nat} {b : Word} (hk : 2 ≤ k) (hr : 0 < r)
    (hm : ∀ x ∈ b, x ≤ r) (i n : Nat) (hi : i+1 < k) (he : i+n=r+k-1) :
    gap k b i n = joinCount k r b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [gap_step hi]
    by_cases hl : i+2=k
    · have ht : n = r := by omega
      have hz : gap k b (i+1) n = 0 := by
        simpa [show n-1+1=n by omega] using gap_last hl b (n-1)
      rw [hz, ht, Int.zero_add]
      have ha : row k r (i+1) = lift k (word k (r-1)) := by
        simpa [show r-1+1=r by omega] using row_final hl (r-1)
      rw [ha]
      rfl
    · have hj : i+2 < k := by omega
      have hnb : n ∉ b := fun hn => by have := hm n hn; omega
      obtain ⟨u, hu⟩ := word_last k n
      obtain ⟨y, v, hv, _⟩ := row_head hk hi n
      rw [ih (i+1) hj (by omega), hu, hv, occ_blocked u v (Or.inl hnb)]
      omega

theorem last_defect {k r : Nat} {b : Word} (hk : 2 ≤ k) (hr : 0 < r)
    (hm : ∀ x ∈ b, x ≤ r) : defect k b (r+k-1) = joinCount k r b := by
  rw [← gap_root]
  exact last_only hk hr hm 0 _ (by omega) (by omega)

theorem numerator_last {k M : Nat} {b : Word} (hk : 2 ≤ k) (hm : ∀ x ∈ b, x ≤ M) :
    numerator k b (M+3*k-2) = -joinCount k (M+k) (lift k b) := by
  have hl : ∀ x ∈ lift k b, x ≤ M+k := by
    intro x hx
    obtain ⟨a, ha, he⟩ := lift_mem.mp hx
    have := hm a ha
    omega
  have ht := bound_delay (defect_bound hk hm) k
  rw [numerator, plus, ht _ (by omega), Int.add_zero,
    show M+3*k-2=k-1+(M+k+k-1) by omega, edge_conv (D_degree hk).1 (defect_bound hk hl),
    last_defect hk (by omega) hl]
  simp [D, show k-1≠0 by omega, show k-1<k by omega]

theorem transient_iff {k M : Nat} {b : Word} (hk : 2 ≤ k) (h : Low k b)
    (hm : ∀ x ∈ b, x ≤ M) (j : Nat) :
    Degree (power (D k) (j+2) ⊛ tower k b (j+1)) (M+(j+1)*k+2*k-2) ↔
      Crosses (lift k b) (word k (M+k)) (lift k (word k (M+k-1))) := by
  rw [tower_formula hk h, Nat.succ_mul, show M+(j*k+k)+2*k-2=M+3*k-2+j*k by omega,
    Degree, and_iff_right (bound_delay (numerator_bound hk hm) (j*k)), delay_at,
    numerator_last hk hm, Int.neg_ne_zero, crossing_iff]
  have := occ_append (lift k b) (word k (M+k)) (lift k (word k (M+k-1)))
  unfold joinCount
  omega

theorem reduced_formula {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : ¬ Appears k b) (j : Nat) :
    power (D k) (j+1) ⊛ tower k b (j+1) = delay (j*k) (defect k (lift k b)) := by
  induction j with
  | zero =>
    have hz : ∀ i, counts k b i = 0 := by
      intro i
      apply Classical.byContradiction
      exact fun h => ha ((occurs_iff hb).mpr ⟨i, h⟩)
    rw [power, power, conv_unit, tower_one, count_lift, Nat.zero_mul, delay_zero]
    funext n
    simp [plus, delay, hz]
  | succ j ih =>
    rw [power, conv_assoc, tower_step hk hb, delay_conv, ih, ← delay_add,
      Nat.succ_mul, Nat.add_comm k]

theorem reduced_transient_iff {k M : Nat} {b : Word} (hk : 2 ≤ k) (hb : b ≠ [])
    (ha : ¬ Appears k b) (hm : ∀ x ∈ b, x ≤ M) (j : Nat) :
    Degree (power (D k) (j+1) ⊛ tower k b (j+1)) (M+(j+1)*k+k-1) ↔
      Crosses (lift k b) (word k (M+k)) (lift k (word k (M+k-1))) := by
  have hl : ∀ x ∈ lift k b, x ≤ M+k := by
    intro x hx
    obtain ⟨a, h', he⟩ := lift_mem.mp hx
    have := hm a h'
    omega
  rw [reduced_formula hk hb ha, Nat.succ_mul, show M+(j*k+k)+k-1=M+k+k-1+j*k by omega,
    Degree, and_iff_right (bound_delay (defect_bound hk hl) (j*k)), delay_at,
    last_defect hk (by omega) hl, crossing_iff]
  have := occ_append (lift k b) (word k (M+k)) (lift k (word k (M+k-1)))
  unfold joinCount
  omega

end Bonacci
