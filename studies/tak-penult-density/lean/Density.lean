import Stripes
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

namespace Penults
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

open Filter Topology

def sizes (n : ℕ) : Set ℕ := {m | ∃ T, Penult (grid n) T ∧ T.card=m}
def L (n : ℕ) : ℕ := sInf (sizes n)
def Conjecture3 : Prop :=
  ∃ a b : ℝ, ∀ n : ℕ, 1≤n → (n:ℝ)^2/3 + a*n + b ≤ L n

theorem unit_convention : L 1=0 := by
  have e : sizes 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨T,p,_⟩
    exact no_unit_penult ⟨T,p⟩
  rw [L,e,Nat.sInf_empty]

theorem least (hn : 2≤n) : ∃ T, Penult (grid n) T ∧ T.card=L n := by
  obtain ⟨T,p⟩ := exists_penult hn
  exact Nat.sInf_mem (s:=sizes n) ⟨_,T,p,rfl⟩

theorem minimum_lower (hn : 2≤n) : n^2 + 4 ≤ 3*L n + 4*n := by
  obtain ⟨T,p,e⟩ := least hn
  have h := lower hn p
  rw [e] at h
  omega

theorem minimum_upper (hn : 4≤n) : L n ≤ n*((n+2)/3)+6*n := by
  obtain ⟨T,p,e⟩ := seed_extension hn
  exact (Nat.sInf_le (s:=sizes n) ⟨T,p,rfl⟩).trans e

theorem upper_linear (hn : 4≤n) : 3*L n ≤ n^2+20*n := by
  have u := Nat.mul_le_mul_left 3 (minimum_upper hn)
  have t := Nat.mul_le_mul_left n (show 3*((n+2)/3)≤n+2 by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm n 3,Nat.mul_assoc,Nat.mul_add n n 2] at t
  rw [sq]
  omega

theorem sharpened (hn : 2≤n) : (n:ℝ)^2/3 + (-4/3:ℝ)*n + 4/3 ≤ L n := by
  have h : (n:ℝ)^2+4≤3*L n+4*n := by exact_mod_cast minimum_lower hn
  linarith

theorem conjecture3 : Conjecture3 := by
  refine ⟨-4/3,0,fun k hk => ?_⟩
  rcases eq_or_lt_of_le hk with rfl|t
  · rw [unit_convention]
    norm_num
  linarith [sharpened t]

theorem density : Tendsto (fun n : ℕ => (L n:ℝ) / (n:ℝ)^2) atTop (𝓝 (1/3)) := by
  have lo : Tendsto (fun k : ℕ => 1/3 - (4/3:ℝ)/k) atTop (𝓝 (1/3)) := by
    simpa using (tendsto_const_nhds (x:=(1/3:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (4/3:ℝ))
  have hi : Tendsto (fun k : ℕ => 1/3 + (20/3:ℝ)/k) atTop (𝓝 (1/3)) := by
    simpa using (tendsto_const_nhds (x:=(1/3:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (20/3:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have p : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    field_simp
    linarith [sharpened hk]
  filter_upwards [eventually_ge_atTop 4] with k hk
  have p : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have u : (3:ℝ)*L k ≤ (k:ℝ)^2+20*k := by exact_mod_cast upper_linear hk
  field_simp
  linarith

end
end Penults
