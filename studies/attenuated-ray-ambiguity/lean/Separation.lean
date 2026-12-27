import Sweep

namespace RayMask

variable {N : ℕ} {F G : Grid} {d e : Channel} {l k : List Channel}

theorem extend_end (h : Ends N F) (l : List Channel) :
    Ends (N+l.length) (weave l F) := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    intro n hn y
    simp only [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n => rw [weave,diff,ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]

theorem scan_tail (hf : Ends N F) (hd : d.2 ≠ 0) (j : ℕ)
    (h : Ends (N+j) (scan d F)) : Ends N (scan d F) ∧ ∀ y, scan d F N y = 0 := by
  have down (n : ℕ) (hn : N ≤ n) (ht : Ends n (scan d F)) (y : ℤ) : scan d F n y = 0 := by
    have he := ht (n+1) (by omega) (y+d.1)
    rw [scan,hf _ (by omega),zero_add,add_sub_cancel_right] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have ha : Ends N (scan d F) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      apply ih
      intro n hn y
      by_cases he : n = N+(j+1)
      · subst n
        exact down _ (by omega) h y
      · exact h n (by omega) y
  exact ⟨ha,down N le_rfl ha⟩

theorem final_end (hf : Ends N F) (hz : ∀ y, scan d F N y = 0) : Ends N (scan d F) := by
  intro n hn y
  induction n, hn using Nat.le_induction generalizing y with
  | base => rw [scan,hf _ (by omega),hz,mul_zero,zero_add]
  | succ n hn ih => rw [scan,hf _ (by omega),ih,mul_zero,zero_add]

theorem readings (hf : Ends N F) (hl : Active l) :
    Silent N l F ↔ Ends N (sweep l F) := by
  induction l generalizing F with
  | nil => exact iff_of_true trivial hf
  | cons d l ih =>
    rw [Silent,sweep]
    constructor
    · rintro ⟨hz,h⟩
      exact (ih (final_end hf hz) (parts hl).2).mp h
    · intro h
      have ht := extend_end h l
      rw [weave_sweep] at ht
      obtain ⟨ha,hb⟩ := scan_tail hf (parts hl).1 l.length ht
      exact ⟨hb,(ih ha (parts hl).2).mpr h⟩

/-- If two distinct gains or shifts govern the same tail, a bounded
nonzero row would either repeat to the right or have conflicting values. -/
theorem right_shift (hF : RightBounded F) (n : ℕ) (ha : d.1 < e.1) (he : e.2 ≠ 0)
    (h : ∀ y, d.2 * F n (y-d.1) = e.2 * F n (y-e.1)) (y : ℤ) : F n y = 0 := by
  obtain ⟨b,hb⟩ := hF n
  have step (p : ℤ) (hp : F n p ≠ 0) : F n (p+(e.1-d.1)) ≠ 0 := by
    have ht := h (p+e.1)
    rw [add_sub_cancel_right] at ht
    intro hz
    rw [show p+(e.1-d.1) = p+e.1-d.1 by omega] at hz
    rw [hz,mul_zero] at ht
    exact mul_ne_zero he hp ht.symm
  by_contra hy
  have more (k : ℕ) : ∃ p : ℤ, y+k ≤ p ∧ F n p ≠ 0 := by
    induction k with
    | zero => exact ⟨y,by simp,hy⟩
    | succ k ih =>
      obtain ⟨p,hp,hz⟩ := ih
      exact ⟨_,by push_cast; omega,step p hz⟩
  obtain ⟨p,hp,hz⟩ := more (b-y+1).toNat
  have := hb p hz
  omega

theorem coprime_tail (hF : RightBounded F) (hd : d.2 ≠ 0) (he : e.2 ≠ 0) (hne : d ≠ e)
    (h₁ : Ends N (diff d F)) (h₂ : Ends N (diff e F)) : Ends N F := by
  intro n hn y
  have h (z : ℤ) : d.2 * F n (z-d.1) = e.2 * F n (z-e.1) := by
    have a := h₁ (n+1) (by omega) z
    have b := h₂ (n+1) (by omega) z
    rw [diff] at a b
    exact (sub_eq_zero.mp a).symm.trans (sub_eq_zero.mp b)
  rcases lt_trichotomy d.1 e.1 with ha | ha | ha
  · exact right_shift hF n ha he h y
  · have ht := h (y+e.1)
    rw [ha,add_sub_cancel_right] at ht
    by_contra hy
    exact hne (Prod.ext ha (mul_right_cancel₀ hy ht))
  · exact right_shift hF n ha hd (fun z => (h z).symm) y

theorem join_two (hb : RightBounded F) (hd : d.2 ≠ 0) (he : e.2 ≠ 0) (hne : d ≠ e)
    (h₁ : Ends N (scan d F)) (h₂ : Ends N (scan e F)) : Ends N (scan d (scan e F)) := by
  apply coprime_tail (scan_bounded (scan_bounded hb e) d) hd he hne
  · rwa [diff_scan]
  · rwa [scan_comm,diff_scan]

theorem join_one (hb : RightBounded F) (hf : Ends N F)
    (hd : d.2 ≠ 0) (hl : Active l) (hne : d ∉ l)
    (h₁ : Ends N (scan d F)) (h₂ : Ends N (sweep l F)) : Ends N (scan d (sweep l F)) := by
  induction l generalizing F with
  | nil => exact h₁
  | cons e l ih =>
    have hh := (readings hf hl).mpr h₂
    rw [Silent] at hh
    have ht := final_end hf hh.1
    simp only [List.mem_cons,not_or] at hne
    exact ih (scan_bounded hb e) ht (parts hl).2 hne.2
      (join_two hb hd (parts hl).1 hne.1 h₁ ht) h₂

theorem combine (hb : RightBounded F) (hf : Ends N F)
    (hl : Active l) (hk : Active k) (hne : ∀ d ∈ l, d ∉ k)
    (h₁ : Ends N (sweep l F)) (h₂ : Ends N (sweep k F)) : Ends N (sweep (l++k) F) := by
  induction l generalizing F with
  | nil => exact h₂
  | cons d l ih =>
    have hh := (readings hf hl).mpr h₁
    rw [Silent] at hh
    have ht := final_end hf hh.1
    have h := join_one hb hf (parts hl).1 hk (hne _ List.mem_cons_self) ht h₂
    rw [pass] at h
    rw [List.cons_append,sweep]
    exact ih (scan_bounded hb d) ht (parts hl).2
      (fun e he => hne e (List.mem_cons_of_mem _ he)) h₁ h

end RayMask
