import CylLocal

/-!
# Exact equality at one degree, and inversion without comparability
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section
variable {k h n : ℕ} (A B : Profile k h)

/-- The criterion only involves finitely many integer sums on the circle. -/
def Tied (n : ℕ) : Prop :=
  (∀ j < n, delta A B j = 0) ∧ delta A B (n+1) = 0 ∧
    (delta A B n = 0 ∨ spectrum A 1 = 2)

theorem delta_zero (he : ∀ d ≤ k+h, spectrum A d = spectrum B d) (t : ℕ) :
    delta A B t = 0 := by
  have hp : pot (k+h) (spectrum A) t = pot (k+h) (spectrum B) t := by
    refine sum_congr rfl fun d hd => ?_
    rw [he d (Nat.le_of_lt_succ (mem_range.mp hd))]
  simp [delta,hp]

theorem tie_test (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B)) (n : ℕ) :
    count A n = count B n ↔ Tied A B n := by
  by_cases he : ∀ d ≤ k+h, spectrum A d = spectrum B d
  · simp [Tied, same_counts A B he, delta_zero A B he]
  obtain ⟨hk',_,ha⟩ := separated A B hk hh hab he
  have hb : 1 ≤ spectrum B 1 := by
    by_contra! hn
    have := packed_unit B hk' hh (packed_from_one B hk' hh (by omega))
    omega
  by_cases hz : ∀ j < n, delta A B j = 0
  · unfold Tied
    rw [and_iff_right hz]
    by_cases hn : k+h < n
    · have hl := (half_test A B hk hh hab (show k+h < 2*n by omega)).not.mpr he
      obtain ⟨t,ht,ht'⟩ := short_hinge A B hab he
      have := hz t (by omega)
      unfold delta at this
      omega
    have hd := delta_nonneg A B hab (n+1)
    have hd' := delta_nonneg A B hab n
    match n with
    | 0 =>
      have h0 (P : Profile k h) : count P 0 = 1 := by
        rw [stable P hk (L := 0) (by omega), finite_reduce _ (by omega)]
        simp [prefixProd, spectrum_zero P hk]
      simp [h0,delta_low A B hk]
    | 1 =>
      have ht := first_change A B hk (show 0 < 1 by decide) (by omega)
        (by intro j hj; simp [show j = 0 by omega, spectrum_zero _ hk])
      rw [delta_low A B hk le_rfl, show 1+1=2 by decide, delta_two A B hk hh]
      omega
    | 2 =>
      have ht := delta_quadratic A B hk hh
      rw [show 2+1=3 by decide] at hd ⊢
      have hx := delta_two A B hk hh
      have hp : 0 ≤ ((spectrum A 1 : ℤ) + spectrum B 1 - 3) * delta A B 2 :=
        mul_nonneg (by omega) hd'
      rw [show count A 2 = count B 2 ↔
            delta A B 3 = 0 ∧ ((spectrum A 1 : ℤ) + spectrum B 1 - 3) * delta A B 2 = 0
            by omega, mul_eq_zero]
      omega
    | d+3 =>
      have ht := delta_local A B hk (show 1 < d+2 by omega) (by omega)
        (fun j hj => hz j (by omega))
      have hp : 0 ≤ ((spectrum A 1 : ℤ) - 2) * delta A B (d+3) := mul_nonneg (by omega) hd'
      change count A (d+3) - count B (d+3) =
        delta A B (d+3+1) + ((spectrum A 1 : ℤ)-2) * delta A B (d+3) at ht
      rw [show count A (d+3) = count B (d+3) ↔
            delta A B (d+3+1) = 0 ∧ ((spectrum A 1 : ℤ) - 2) * delta A B (d+3) = 0
            by omega, mul_eq_zero]
      omega
  · push Not at hz
    obtain ⟨t,ht,hd⟩ := hz
    have hlt := delta_nonneg A B hab t
    unfold delta at hd hlt
    have hx := strict_hinge A B hk hh hab (t := t) (by omega) ht
    exact iff_of_false hx.ne' fun he => hd (he.1 _ ht)

/-- The prefix through floor(N/2)−1 determines every residue. -/
theorem finite_inversion (hk : 0 < k) :
    (∀ n, 2*(n+1) ≤ k+h → count A n = count B n) ↔
    ∀ d ≤ k+h, spectrum A d = spectrum B d := by
  refine ⟨fun he => ?_, fun he n _ => same_counts A B he n⟩
  have heq (d : ℕ) (hd : 2*(d+1) ≤ k+h) : spectrum A d = spectrum B d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd0 : d = 0
      · simp [hd0, spectrum_zero _ hk]
      have ht := first_change A B hk (by omega : 0 < d) (by omega)
        (fun j hj => ih j hj (by omega))
      rw [he d hd] at ht
      omega
  have hshort (t : ℕ) (ht : 2*t ≤ k+h) : pot (k+h) (spectrum A) t = pot (k+h) (spectrum B) t := by
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d < t
    · rw [heq d (by omega)]
    rw [Nat.sub_eq_zero_of_le (by omega : t ≤ d), zero_mul, zero_mul]
  apply pot_injective
  intro t
  by_cases ht : k+h ≤ t
  · exact tail_equal A B _ ht
  by_cases hs : 2*t ≤ k+h
  · exact hshort _ hs
  have := hshort (k+h-t) (by omega)
  have := mirror_pot A B (show t ≤ k+h by omega)
  omega

theorem packed_test (hk : 0 < k) (hh : 0 < h) (hn : 3 ≤ n) :
    count A n = count (clump hk h) n ↔ Packed A := by
  have hp := clump_packed hk h
  have hab := rank_order A _ (packed_order A _ hh hp)
  rw [← packed_iff A _ hh hp]
  refine ⟨fun he => ?_, fun he => same_counts A _ he n⟩
  by_contra hne
  obtain ⟨hk',_,ha⟩ := separated A _ hk hh hab hne
  have hz := ((tie_test A _ hk hh hab n).mp he).1 2 (by omega)
  rw [delta_two A _ hk hh, packed_unit _ hk' hh hp] at hz
  omega

end
end Cylinder
