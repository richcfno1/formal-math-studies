import AllTests
open Finset
namespace PartialSums
variable {ι : Type} {b p : ℕ} {s t : Finset ι} {K : ι → ℕ}

theorem sparse (hp : 2 ≤ p) (hpb : 2*p ≤ b+1) (ht : Short b p s K p) : Clear b p s K := by
  intro j
  let f i := digit b (K i) j
  let u := s.filter fun i => f i ≠ 0
  have hu : u ⊆ s := filter_subset _ _
  have small : ∀ v ⊆ u, v.card ≤ p → Clear b p v K := by
    intro v hv hvp
    apply passed hp hpb
    intro w hw
    exact ht w ((hw.trans hv).trans hu) ((card_le_card hw).trans hvp)
  by_cases h : u.card ≤ p
  · have e : u.sum f = s.sum f := sum_filter_of_ne (by intros; assumption)
    change s.sum f < p
    rw [← e]
    exact small u (Subset.refl _) h j
  · obtain ⟨v,hv,he⟩ := exists_subset_card_eq (show p ≤ u.card by omega)
    have h1 : v.card ≤ v.sum f := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp (hv hi)).2)
    exact False.elim ((not_le_of_gt (small v hv he.le j)) (he.ge.trans h1))

theorem small_iff (hp : p.Prime) (hpb : 2*p ≤ b+1) (hr : Rows b p s K) :
    Survives b p s K ↔ Short b p s K p := by
  have hh := hp.two_le
  rw [criterion (by omega) hp hr]
  exact ⟨fun h t ht _ => h.passes hh (by omega) t ht,sparse hh hpb⟩

theorem sharp_size (hp : p.Prime) (hpb : p ≤ b) :
    let U := (univ : Finset (Fin p))
    let f := fun _ : Fin p => 1
    Rows b p U f ∧ Short b p U f (p-1) ∧ ¬Survives b p U f := by
  have h2 := hp.two_le
  have hr : Rows b p (univ : Finset (Fin p)) (fun _ => 1) :=
    fun _ _ => validLow (show 1 < b by omega) h2
  refine ⟨hr,?_,?_⟩
  · intro t _ ht
    simp only [sum_const,smul_eq_mul,mul_one]
    exact validLow (by omega) (by omega)
  · intro h
    have hh := ((criterion (by omega) hp hr).mp h) 0
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)] at hh

end PartialSums
