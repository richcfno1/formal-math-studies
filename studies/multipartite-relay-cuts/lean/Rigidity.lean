import Charges

noncomputable section
namespace Relay
open Finset

open scoped Classical

theorem matrix_eq {I J : Type} {s : Finset I} {t : Finset J} {f g : I → J → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ t, f i j ≤ g i j)
    (he : (∑ i ∈ s, ∑ j ∈ t, g i j) ≤ ∑ i ∈ s, ∑ j ∈ t, f i j) :
    ∀ i ∈ s, ∀ j ∈ t, f i j = g i j := by
  have r : ∀ i ∈ s, (∑ j ∈ t, f i j) ≤ ∑ j ∈ t, g i j :=
    fun i hi => sum_le_sum (h i hi)
  intro i hi
  exact (sum_eq_sum_iff_of_le (h i hi)).mp
    ((sum_eq_sum_iff_of_le r).mp (le_antisymm (sum_le_sum r) he) i hi)

variable {I V : Type} [Fintype I] [Fintype V]

def part (U : Finset I) (x : I → I → ℝ) (i j : I) :=
  ((if i ∈ U then x i j else 0)+(if j ∈ U then x j i else 0))/2

theorem part_total (U : Finset I) (x : I → I → ℝ) :
    (∑ i, ∑ j, part U x i j) = ∑ i ∈ U, ∑ j, x i j := by
  simp only [part,div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [sum_comm (f := fun i j => if j ∈ U then x j i else 0)]
  simp
  ring

variable {U : Finset I} {x c : I → I → ℝ} {b : I → ℝ}

theorem saturated (h : Shares b c x) (ht : need b U = Cut c U) :
    ∀ i j, i ∈ U ∨ j ∈ U → x i j + x j i = c i j ∧ (j ∉ U → x j i = 0) := by
  have he : Cut c U ≤ ∑ i, ∑ j, part U x i j := by
    rw [part_total, ← ht]
    exact sum_le_sum fun i _ => h.2.2 _
  have ha (i : I) (_ : i ∈ univ) (j : I) (_ : j ∈ univ) :
      part U x i j ≤ if i ∈ U ∨ j ∈ U then c i j/2 else 0 := by
    unfold part
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
      simp [hi,hj] <;> linarith [h.2.1 i j,h.1 i j,h.1 j i]
  intro i j h0
  have eq := matrix_eq ha he i (mem_univ _) j (mem_univ _)
  rw [ite_eq_left h0,part] at eq
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · simp [hi,hj] at eq
    exact ⟨by linarith,fun e => (e hj).elim⟩
  · simp [hi,hj] at eq
    constructor
    · linarith [h.2.1 i j,h.1 j i]
    · intro _
      linarith [h.2.1 i j,h.1 j i]
  · simp [hi,hj] at eq
    exact ⟨by linarith [h.2.1 i j,h.1 i j],fun e => (e hj).elim⟩
  · exact (h0.elim hi hj).elim

variable {G : Fabric I V} {Q : Quota I} {f : Flow V} {d : Demand V}

theorem tight_links (hd : Admissible G d) (hf : Routes G Q d f)
    (ht : need (target G) U = Cut (budget G Q) U) {u v : V}
    (hu : G.group u ∈ U) (hne : G.group u ≠ G.group v) :
    load f u v = Q.bound (G.group u) (G.group v) * G.weight u * G.weight v ∧
    (G.group v ∉ U → spent G f (G.group v) (G.group u) = 0) := by
  obtain ⟨he,hz⟩ := saturated (charge_shares G hd hf) ht (G.group u) (G.group v) (.inl hu)
  refine ⟨?_,hz⟩
  have e := charges G hf hne
  rw [he,budget,mass,mass,mul_sum (s := sites G (G.group u)),sum_mul] at e
  simp_rw [mul_sum] at e
  have h (a : V) (ha : a ∈ sites G (G.group u)) (b : V) (hb : b ∈ sites G (G.group v)) :
      load f a b ≤ Q.bound (G.group u) (G.group v)*G.weight a*G.weight b := by
    have h1 := (mem_sites G _ _).mp ha
    have h2 := (mem_sites G _ _).mp hb
    simpa only [h1,h2] using hf.capacity a b (fun he => hne (h1.symm.trans (he.trans h2)))
  exact matrix_eq h e u ((mem_sites _ _ _).mpr rfl) v ((mem_sites _ _ _).mpr rfl)

end Relay
