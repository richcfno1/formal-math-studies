import Matching

/-! Moving between arbitrary assignments and a fixed supported one. -/
namespace Rent
open Finset
variable {V : Type} [Fintype V]

def Assigned (v : V → V → ℤ) (e : Equiv.Perm V) (x : V → ℤ) :=
  ∀ i j, v i j - x j ≤ v i (e i) - x (e i)

def Protected (v : V → V → ℤ) (r : ℤ) (e : Equiv.Perm V) (x : V → ℤ) :=
  ∀ u, Nearby v u r → Assigned u e x

variable {v : V → V → ℤ} {r : ℤ} {x p : V → ℤ} {e : Equiv.Perm V}

theorem optimum (h : Fair v p) (e : Equiv.Perm V) :
    welfare v e ≤ ∑ i, v i i := by
  have hs := sum_le_sum (s := univ) fun i _ => h i (e i)
  rw [sum_sub_distrib, sum_sub_distrib,Equiv.sum_comp] at hs
  unfold welfare
  omega

theorem transfer (hp : Fair v p) (h : Assigned v e x) : Fair v x := by
  have hle (i : V) (_ : i ∈ univ) := h i i
  have hs := sum_le_sum hle
  have he : ∑ i, (v i i - x i) = ∑ i, (v i (e i) - x (e i)) := by
    rw [sum_sub_distrib, sum_sub_distrib,Equiv.sum_comp] at hs ⊢
    have := optimum hp e
    unfold welfare at this
    omega
  intro i j
  rw [(sum_eq_sum_iff_of_le hle).mp he i (mem_univ i)]
  exact h i j

theorem nearby_self (hr : 0 ≤ r) (v : V → V → ℤ) : Nearby v v r := by
  intro i
  simpa using hr

variable [DecidableEq V]

theorem fixed_assignment (hp : Fair v p) (hr : 0 ≤ r) :
    (∃ e, Protected v r e x) ↔ Robust v r x := by
  refine ⟨?_,fun h => ⟨Equiv.refl _,fun u hu => h u hu⟩⟩
  rintro ⟨e,he⟩
  have hx := transfer hp (he v (nearby_self hr _))
  by_cases hz : r = 0
  · subst r
    exact (robust_iff le_rfl _ _).mpr ((fair_iff _ _).mp hx)
  have hid (i : V) : e i = i := by
    by_contra hne
    let u := fun a b => v a b + if b = i then r else 0
    have hn : Nearby v u r := by
      intro a
      simp only [u,add_sub_cancel_left]
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [abs_of_nonneg hr]
      · intro b _ hb
        simp [hb]
    have h := he u hn i i
    simp only [u,ite_true,ite_eq_right hne] at h
    have := hx i (e i)
    omega
  intro u hu i j
  simpa only [hid] using he u hu i j

def moves (e : Equiv.Perm V) : ℤ := ∑ i, if i = e i then 0 else 1

theorem sum_margin (v : V → V → ℤ) (r : ℤ) (e : Equiv.Perm V) :
    ∑ i, margin v r i (e i) = (∑ i, v i i) - welfare v e - r * moves e := by
  rw [welfare,moves,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = e i
  · rw [← h]; simp [margin]
  · simp [margin,h]

end Rent
