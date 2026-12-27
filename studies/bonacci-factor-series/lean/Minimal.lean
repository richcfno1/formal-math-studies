import Signs

/-! Exact eventual recurrence ideals, including signed integer filters. -/

namespace Bonacci

/-- Every polynomial filter killing a tail is a polynomial multiple of D^s, and conversely. -/
def Exact (k : Nat) (f : Series) (s : Nat) : Prop :=
  ∀ q, Poly q → (Poly (q ⊛ f) ↔ ∃ r, Poly r ∧ q = power (D k) s ⊛ r)

/-- A nonzero nonnegative representative of the numerator modulo D. -/
def Top (k : Nat) (f : Series) (s : Nat) : Prop :=
  ∃ p r, Poly p ∧ (∀ i, 0 ≤ p i) ∧ (∃ i, p i ≠ 0) ∧ Poly r ∧
    power (D k) s ⊛ f = plus p (D k ⊛ r)

theorem poly_power {k : Nat} (hk : 2 ≤ k) (s : Nat) :
    Poly (power (D k) s) := ⟨s*(k-1), (power_degree hk s).1⟩

theorem top_poly {k s : Nat} {f : Series} (hk : 2 ≤ k) (h : Top k f s) :
    Poly (power (D k) s ⊛ f) := by
  obtain ⟨p, r, hp, _, _, hr, he⟩ := h
  rw [he]
  exact poly_plus hp (poly_conv (D_poly hk) hr)

theorem top_step {k s d : Nat} {u f b : Series} (hk : 2 ≤ k) (h : Top k u (s+1))
    (hb : Poly b) (he : D k ⊛ f = plus b (delay d u)) : Top k f (s+2) := by
  obtain ⟨p, r, hp, hn, ⟨a, ha⟩, hr, hu⟩ := h
  refine ⟨delay d p, plus (power (D k) s ⊛ b) (delay d r), poly_delay d hp, ?_,
    ⟨a+d, by rw [delay_at]; exact ha⟩,
    poly_plus (poly_conv (poly_power hk s) hb) (poly_delay d hr), ?_⟩
  · intro n
    unfold delay
    split
    · exact Int.le_refl _
    · exact hn _
  rw [power, conv_assoc, he, conv_comm, conv_plus, conv_comm b, conv_delay,
    conv_comm u, hu, delay_plus, power_succ, conv_assoc, conv_comm (D k) (plus _ _),
    conv_plus, conv_comm _ (D k), conv_delay, conv_comm r]
  funext n
  unfold plus
  omega

theorem top_base {k : Nat} {f : Series} (hk : 2 ≤ k) (hp : Poly (D k ⊛ f))
    (hn : ∀ n, 0 ≤ (D k ⊛ f) n) (hne : ∃ i, f i ≠ 0) : Top k f 1 := by
  obtain ⟨j, hj⟩ := hne
  have hex : ∃ i, (D k ⊛ f) i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hj
    exact D_clear hk (fun n => by
      apply Classical.byContradiction
      intro he
      exact h ⟨n, he⟩) j
  refine ⟨D k ⊛ f, scale 0 f, hp, hn, hex, ⟨0, fun n _ => by simp [scale]⟩, ?_⟩
  rw [power, power, conv_unit, conv_comm (D k) (scale _ _), conv_scale]
  funext n
  simp [plus, scale]

theorem top_divides {k s : Nat} {f q : Series} (hk : 2 ≤ k)
    (h : Top k f (s+1)) (hq : Poly q) (ht : Poly (q ⊛ f)) :
    ∃ v, Poly v ∧ q = D k ⊛ v := by
  obtain ⟨p, r, hp, hn, he, hr, hf⟩ := h
  let v := quotient k q
  have hv : D k ⊛ v = q := D_div hk q
  have hh : Poly (power (D k) (s+1) ⊛ f ⊛ v) := by
    rw [power, conv_assoc, conv_assoc, conv_swap (D k) f, hv, conv_comm f q]
    exact poly_conv (poly_power hk s) ht
  rw [hf, conv_plus, conv_comm (D k) r, conv_assoc, hv] at hh
  have hl := poly_strip hh (poly_conv hr hq)
  exact ⟨v, positive_detects hk hp hn he (by rw [hv]; exact hq) hl, hv.symm⟩

theorem top_exact {k s : Nat} {f : Series} (hk : 2 ≤ k) (h : Top k f s) : Exact k f s := by
  intro q hq
  constructor
  · intro ht
    induction s generalizing f q with
    | zero => exact ⟨q, hq, by rw [power, conv_unit]⟩
    | succ s ih =>
      obtain ⟨v, hv, he⟩ := top_divides hk h hq ht
      have hl : Top k (D k ⊛ f) s := by
        unfold Top at h
        rw [power, conv_assoc] at h
        exact h
      rw [he, conv_comm (D k), conv_assoc] at ht
      obtain ⟨r, hr, hv'⟩ := ih hl _ hv ht
      exact ⟨r, hr, by rw [he, hv', power_succ, conv_assoc]⟩
  · rintro ⟨r, hr, rfl⟩
    rw [conv_comm _ r, conv_assoc]
    exact poly_conv hr (top_poly hk h)

theorem degree_exists {q : Series} (hq : Poly q) (he : ∃ i, q i ≠ 0) :
    ∃ d, Degree q d := by
  obtain ⟨m, hm⟩ := hq
  induction m with
  | zero =>
    refine ⟨0, hm, ?_⟩
    obtain ⟨i, hi⟩ := he
    by_cases h : i = 0
    · exact h ▸ hi
    · exact False.elim (hi (hm i (by omega)))
  | succ m ih =>
    by_cases h : q (m+1) = 0
    · refine ih (fun n hn => ?_)
      by_cases ht : n = m+1
      · exact ht.symm ▸ h
      · exact hm n (by omega)
    exact ⟨m+1, hm, h⟩

theorem degree_unique {f : Series} {d e : Nat} (hd : Degree f d) (he : Degree f e) :
    d = e := by
  by_cases h : d < e
  · exact False.elim (he.2 (hd.1 e h))
  by_cases h' : e < d
  · exact False.elim (hd.2 (he.1 d h'))
  omega

theorem order_bound {k s d : Nat} {q f : Series} (hk : 2 ≤ k) (h : Exact k f s)
    (hq : Degree q d) (ht : Poly (q ⊛ f)) : s*(k-1) ≤ d := by
  obtain ⟨r, hr, he⟩ := (h q ⟨d, hq.1⟩).mp ht
  have hne : ∃ i, r i ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hz : r = scale 0 r := by
      funext i
      have : r i = 0 := by
        apply Classical.byContradiction
        intro hn'
        exact hn ⟨i, hn'⟩
      simp [scale, this]
    apply hq.2
    rw [he, hz, conv_comm, conv_scale]
    simp [scale]
  obtain ⟨m, hm⟩ := degree_exists hr hne
  rw [he] at hq
  rw [degree_unique hq (degree_conv (power_degree hk s) hm)]
  omega

end Bonacci
