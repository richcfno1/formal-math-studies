import Ratio

noncomputable section
namespace Campbell
open scoped Classical


open Filter Topology

variable {b d m n M N r s : ℕ}

def lowRatio (b d N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ratio b n ≤ factor d)

theorem low_count (hd : Safe b d) (N : ℕ) :
    (lowRatio b d N).card ≤ b^(200*d+1) + (exceptions b d N).card := by
  have hi : lowRatio b d N ⊆ Finset.range (b^(200*d+1)) ∪ exceptions b d N := by
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_union,Finset.mem_range]
    by_cases he : n < b^(200*d+1)
    · exact Or.inl he
    right
    exact Finset.mem_filter.mpr ⟨hl,by_contra fun h => (large_ratio hd (le_of_not_gt he) h).not_ge hu⟩
  have he := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  rwa [Finset.card_range] at he

theorem low_density_bound (hd : Safe b d) (hN : b^50 ≤ N) (hM : (2*M)^4 ≤ N)
    (ht : 2*M*b^(200*d+1) ≤ N) : M*(lowRatio b d N).card ≤ N := by
  have hu := density_bound hd hN hM
  have hv := Nat.mul_le_mul_left M (low_count hd N)
  nlinarith

theorem density_zero (hd : Safe b d) :
    Tendsto (fun N : ℕ => ((lowRatio b d N).card:ℝ)/N) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  let K := k+1
  have hk' : (1:ℝ)/K < ε := by simpa [K] using hk
  apply eventually_atTop.mpr
  refine ⟨b^50 + (2*K)^4 + 2*K*b^(200*d+1) + 1,?_⟩
  intro N hN
  have hu := low_density_bound (M:=K) hd (show b^50≤N by omega) (by omega) (by omega)
  have hn : 0<N := by omega
  have hK : 0<K := Nat.succ_pos _
  apply lt_of_le_of_lt _ hk'
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hu

theorem alphabet_gap (hb : 2≤b) :
    ∃ a : ℝ, 1 < a ∧
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun n => ratio b n ≤ a)).card : ℝ) / N) atTop (𝓝 0) ∧
    ¬ Tendsto (ratio b) atTop (𝓝 1) :=
  ⟨factor (degree b),factor_gt (safe_general hb).pos,density_zero (safe_general hb),
    no_asymptotic (safe_general hb)⟩

end Campbell
