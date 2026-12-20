import Balance

noncomputable section
namespace Ballot
open Finset Filter Topology

open Real
variable {m q p : ℕ}

theorem recover {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (m : ℕ), N < m → ∀ z : ℝ, 0 < z →
      |log z-log d| ≤ 36/(m:ℝ) → |z-d| < η := by
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x:=log d)) η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (36/ε)
  refine ⟨N,?_⟩
  intro m hm z hz he
  have h₁ : (N:ℝ) < m := by exact_mod_cast hm
  have h₂ := (div_lt_iff₀ hε).mp (hN.trans h₁)
  have h₃ : 36/(m:ℝ) < ε :=
    (div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hm : (0:ℝ)<m)).mpr (by linarith)
  have h₄ := h (x:=log z) (by rw [Real.dist_eq];exact he.trans_lt h₃)
  rw [exp_log hz,exp_log hd,Real.dist_eq] at h₄
  exact h₄

/-- Odd squarefree products in the class -1 modulo q with prescribed
two-sided normalizations at every prime factor. -/
theorem simultaneous [NeZero q] {c d e η : ℝ} (he : 0 < e) (hec : e < c)
    (hcd : c < d) (hη : 0 < η) (N : ℕ) :
    ∃ s : Finset ℕ, Odd s.card ∧
      ∀ p ∈ s, N < p ∧ p.Prime ∧ (p:ZMod q) = -1 ∧
        (|value c s p - d| < η ∨ |value c s p - e| < η) := by
  obtain ⟨n,h₁⟩ := recover ((he.trans hec).trans hcd) hη
  obtain ⟨l,h₂⟩ := recover he hη
  obtain ⟨m,hm,s,hs,ho,hp⟩ := log_balance (q:=q) he hec hcd (max N (max n l))
  refine ⟨s,ho,?_⟩
  intro p h
  obtain ⟨⟨hmin,_⟩,hpp,hq⟩ := (mem_primes q).mp (hs h)
  refine ⟨lt_of_lt_of_le (show N < m by omega) ((Nat.le_self_pow (by decide) _).trans hmin),
    hpp,hq,?_⟩
  have hv := value_pos (he.trans hec) hs h
  rcases hp _ h with h|h
  · exact Or.inl (h₁ m (by omega) _ hv h)
  · exact Or.inr (h₂ m (by omega) _ hv h)

def region (b c u : ℕ) (s : Finset ℕ) (p : ℕ) : Prop :=
  ∃ t : ℕ, |value c s p - ((b:ℝ)*t-1/(4*u))| < 1/(8*u)

theorem select_primes [NeZero q] {b c u : ℕ} (hb : 0 < b) (hbc : b ≤ c)
    (hu : 0 < u) (N : ℕ) :
    ∃ s : Finset ℕ, Odd s.card ∧ ∀ p ∈ s, N < p ∧
      p.Prime ∧ (p:ZMod q) = -1 ∧ region b c u s p := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbc' : (b:ℝ) ≤ c := by exact_mod_cast hbc
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h₀ : 0 < 1/(4*(u:ℝ)) := by positivity
  have h₁ : 1/(4*(u:ℝ)) ≤ 1/4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  obtain ⟨s,ho,hs⟩ := simultaneous (q:=q) (e:=(b:ℝ)*1-1/(4*u))
    (d:=(b:ℝ)*(c+1)-1/(4*u)) (c:=c) (η:=1/(8*u))
    (by linarith) (by linarith) (by nlinarith) (by positivity) N
  refine ⟨s,ho,?_⟩
  intro p hp
  obtain ⟨h₂,h₃,h₄,h₅⟩ := hs p hp
  refine ⟨h₂,h₃,h₄,?_⟩
  rcases h₅ with h|h
  · exact ⟨c+1,by push_cast;exact h⟩
  · exact ⟨1,by push_cast;exact h⟩

end Ballot
