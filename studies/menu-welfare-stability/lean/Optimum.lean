import ProductBound

/-!
# Joint optimization of cuts and probabilities
The normalized ceiling is g^n. Every ceiling above one has this form.
-/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {g : ℝ}

def benchmark (n : ℕ) (b g : ℝ) := value b (factor b g ^ n)

def Attainable (n : ℕ) (V b : ℝ) :=
  {R : ℝ | ∃ r w, Feasible n V r w ∧ Guarantees n V b r w R}

theorem base_ge (hb : Mix b) (hg : 1 < g) (n : ℕ) : 1 ≤ factor b g ^ n :=
  one_le_pow₀ (factor_gt hb hg).le

theorem optimum_bound (hb : Mix b) (hg : 1 < g) (hn : 0 < n)
    (hf : Feasible n (g^n) r w) (h : Guarantees n (g^n) b r w R) :
    R ≤ benchmark n b g := by
  apply (fixed_bound hb hn hf h).trans
  rcases (scale_bound hb hf.1 hg hf.2.1).eq_or_lt with he|hl
  · exact le_of_eq (congrArg (value b) he.symm)
  exact (value_strict hb (base_ge hb hg n) hl).le

theorem optimum (hb : Mix b) (hg : 1 < g) (hn : 0 < n) :
    IsGreatest (Attainable n (g^n) b) (benchmark n b g) := by
  constructor
  · have h := weights_opt hb (geometric_ladder hg) hn
    rw [price_geometric,scale_geometric] at h
    exact ⟨_,_,h⟩
  rintro R ⟨r,w,hf,h⟩
  exact optimum_bound hb hg hn hf h

theorem optimum_unique (hb : Mix b) (hg : 1 < g) (hn : 0 < n)
    (hf : Feasible n (g^n) r w) (h : Guarantees n (g^n) b r w (benchmark n b g))
    (hk : k < n) :
    r k = g ∧ w k = weights b (benchmark n b g) (geometric g) k := by
  have hh := fixed_bound hb hn hf h
  have he : scale b r n = factor b g ^ n := by
    rcases (scale_bound hb hf.1 hg hf.2.1).eq_or_lt with he|hl
    · exact he.symm
    exact ((value_strict hb (base_ge hb hg n) hl).not_ge hh).elim
  have hs (i) (hi : i < n) : r i = g := scale_rigid hb hf.1 hg hf.2.1 he hi
  refine ⟨hs k hk, ?_⟩
  have hl : value b (scale b r n) = benchmark n b g := congrArg (value b) he
  rw [← hl] at h
  have hw := fixed_rigidity hb hf h hk
  rw [hl] at hw
  have hsc (i) (hi : i ≤ n) : scale b r i = scale b (geometric g) i := by
    apply prod_congr rfl
    exact fun j hj => congrArg (factor b) (hs j ((mem_range.mp hj).trans_le hi))
  rw [hw]
  unfold weights
  simp only [hsc 1 (by omega), hsc (k+1) hk, hs 0 hn, hs k hk, geometric]

theorem exact_deficit (hb : Mix b) (hg : 1 < g) (hf : Feasible n (g^n) r w) (R : ℝ) :
    (scale b r n - (1-b))*(factor b g ^ n - (1-b))*(benchmark n b g - R) =
      (1-b)*b*(scale b r n - factor b g ^ n) +
        (factor b g ^ n - (1-b))*leakage n b r w R := by
  rw [leakage_eq hb hf]
  unfold benchmark
  linear_combination value_difference hb (scale_ge hb hf.1 n) (base_ge hb hg n)

theorem stability (hb : Mix b) (hg : 1 < g) (hn : 0 < n)
    (hf : Feasible n (g^n) r w) (h : Guarantees n (g^n) b r w R) :
    factor b g ^ n * (1-b)^2 * b^3 * energy r g n +
      4*(g^n)^2*factor b g*(factor b g ^ n - (1-b))*leakage n b r w R ≤
      4*(g^n)^2*factor b g*(g^n-(1-b))*(factor b g ^ n - (1-b))*(benchmark n b g - R) := by
  have h₁ := mul_le_mul_of_nonneg_left (scale_energy hb hf.1 hg hf.2.1)
    (mul_pos (sub_pos.mpr hb.2) hb.1).le
  have h₂ := exact_deficit hb hg hf R
  have h₃ := (scale_cap hb hf.1 n).trans_eq hf.2.1
  have hp := zero_lt_one.trans (factor_gt hb hg)
  have hd := denom_pos hb (base_ge hb hg n)
  have he := sub_nonneg.mpr (optimum_bound hb hg hn hf h)
  linear_combination h₁ -
    (4*(g^n)^2*factor b g)*h₂ +
    (4*(g^n)^2*factor b g*(factor b g ^ n - (1-b))*(benchmark n b g - R))*h₃

end Menu
