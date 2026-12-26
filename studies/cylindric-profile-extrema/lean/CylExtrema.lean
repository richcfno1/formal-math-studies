import CylCutoff

/-!
# Extremal generating functions with fixed numbers of marked and unmarked sites
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section
variable {k h n : ℕ} (A B : Profile k h)

theorem separated (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B))
    (hne : ¬ ∀ d ≤ k+h, spectrum A d = spectrum B d) :
    2 ≤ k ∧ 2 ≤ h ∧ 2 ≤ spectrum A 1 := by
  have hp : ¬ Packed A := by
    intro ha
    apply hne
    exact pot_injective (fun t =>
      le_antisymm ((rank_order B A (packed_order B A hh ha)).1 t) (hab.1 t))
  have hk' : 2 ≤ k := by
    by_contra! he
    exact hp (thin_packed A (Or.inl (by omega)))
  have hh' : 2 ≤ h := by
    by_contra! he
    exact hp (thin_packed A (Or.inr (by omega)))
  have ha : 2 ≤ spectrum A 1 := by
    by_contra! he
    exact hp (packed_from_one A hk' hh (by omega))
  exact ⟨hk',hh',ha⟩

theorem transfer (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B))
    (hne : ¬ ∀ d ≤ k+h, spectrum A d = spectrum B d) (L : ℕ) :
    Grant 1 2 (euler (k+h) L (spectrum A) - euler (k+h) L (spectrum B)) ∨
      2 ≤ spectrum B 1 := by
  by_cases hb : 2 ≤ spectrum B 1
  · exact Or.inr hb
  obtain ⟨hk',hh',ha⟩ := separated A B hk hh hab hne
  have hp' := packed_from_one B hk' hh (by omega)
  exact Or.inl (compare_one hab (spectrum_zero A hk) (spectrum_zero B hk)
    (packed_unit B hk' hh hp') (packed_two B hk' hh' hp').ge ha (by omega) L)

theorem same_counts (he : ∀ d ≤ k+h, spectrum A d = spectrum B d) (n : ℕ) :
    count A n = count B n := by
  rw [count, count, euler_congr n he]

theorem comparison (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B)) (n : ℕ) :
    count B n ≤ count A n := by
  by_cases he : ∀ d ≤ k+h, spectrum A d = spectrum B d
  · exact (same_counts A B he n).ge
  have hp : Cone (euler (k+h) n (spectrum A) - euler (k+h) n (spectrum B)) := by
    rcases transfer A B hk hh hab he n with h1 | h2
    · exact grant_cone h1
    exact compare_two hab (spectrum_zero A hk) h2 n
  have hpn := hp n
  rw [map_sub, sub_nonneg] at hpn
  exact hpn

theorem extremes (hk : 0 < k) (hh : 0 < h) (n : ℕ) :
    count (clump hk h) n ≤ count A n ∧ count A n ≤ count (regular hk h) n :=
  ⟨comparison _ _ hk hh (rank_order A _ (packed_order A _ hh (clump_packed hk h))) n,
   comparison _ _ hk hh (rank_order _ A (balanced_order _ A (regular_balanced hk h))) n⟩

end
end Cylinder
