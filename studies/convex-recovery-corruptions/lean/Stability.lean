import Free

/-! Exact Hausdorff distance to unrestricted optimal grids, including
the initial sharp linear constant and every later change of regime. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

variable {ε : ℝ}

def drift (q k : ℕ) (R : ℝ) :=
  min (1-(1+4*k:ℝ)*base q) ((1+4*k:ℝ)*(R-base q))

theorem design_free (m h i : ℕ) (R : ℝ) :
    design m h 0 R i = min 1 ((1+4*(↑(i/h):ℝ))*R) := by
  simp only [design,offset,capacity,start,jump,mul_zero,sub_zero,zero_add]
  congr 1
  ring

theorem level_bound (hk : k < q) : (1+4*k:ℝ)*base q ≤ 1-base q := by
  have h1 : (k:ℝ)+1 ≤ q := by exact_mod_cast hk
  obtain ⟨hb,hb',_⟩ := base_id (Nat.zero_lt_of_lt hk)
  nlinarith

theorem difference (hk : i/h < q) :
    design m h 0 R i - design m h 0 (base q) i = drift q (i/h) R := by
  have hb := (base_id (Nat.zero_lt_of_lt hk)).1
  have h1 := level_bound hk
  rw [design_free,design_free,min_eq_right (show (1+4*(↑(i/h):ℝ))*base q ≤ 1 by linarith),
    drift,← min_sub_sub_right]
  congr 1
  ring

theorem drift_nonneg (hk : k < q) (hr : base q ≤ R) : 0 ≤ drift q k R := by
  have hb := (base_id (Nat.zero_lt_of_lt hk)).1
  exact le_min (by linarith [level_bound hk])
    (mul_nonneg (by positivity) (sub_nonneg.mpr hr))

theorem spread_bound (b : Blocks m h q w) (hr : base q ≤ R) (hi : i < m) (hj : j < m) :
    spread m h 0 R i j ≤ 1 := by
  have p := design_plan b (zero_spacing m) ((radius_zero b.pos h w).trans_le hr)
  have h1 := (p.grid.sites i (mem_range.mpr hi)).2
  have h2 := ((p.swap b.size.2 b.size.1).grid.sites j (mem_range.mpr hj)).1
  exact (min_le_right _ _).trans (by linarith)

theorem fee_free (h i j : ℕ) (R : ℝ) : fee h 0 R i j = 4*(count h i j)*R := by
  rw [fee,jump]
  ring

theorem stability (b : Blocks m h q w) (hr : base q ≤ R) :
    Near m h 0 R (base q) ε ↔ ∀ k < q, drift q k R ≤ ε := by
  have hz := radius_zero b.pos h w
  rw [near_iff b (zero_spacing m) (hz.trans_le hr) hz.le]
  obtain ⟨hb,hb',_⟩ := base_id b.pos
  constructor
  · rintro ⟨h1,_⟩ k hk
    have hi : k*h < m := by simpa using b.inside b.size.1 hk
    have he : k*h/h = k := Nat.mul_div_cancel _ b.size.1
    have hh := h1 _ hi
    rw [difference (by rw [he];exact hk : k*h/h < q),he] at hh
    exact hh
  intro hd
  have he := (drift_nonneg b.pos hr).trans (hd _ b.pos)
  constructor
  · intro i _
    by_cases hk : i/h < q
    · rw [difference hk]
      exact hd _ hk
    have hq : (q:ℝ) ≤ ↑(i/h) := Nat.cast_le.mpr (by omega)
    have h1 : 1 ≤ (1+4*(↑(i/h):ℝ))*base q := by nlinarith
    rw [design_free,design_free,min_eq_left h1]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans he
  intro i hi j hj
  have h1 := spread_bound b hr hi hj
  have h2 : spread m h 0 R i j ≤ fee h 0 R i j := min_le_left _ _
  rw [fee_free] at h2 ⊢
  by_cases hk : count h i j < q
  · have h3 := hd _ hk
    have h4 : (count h i j:ℝ)+1 ≤ q := by exact_mod_cast hk
    rcases le_total (1-(1+4*(count h i j:ℝ))*base q)
        ((1+4*(count h i j:ℝ))*(R-base q)) with hm|hm
    · rw [drift,min_eq_left hm] at h3
      nlinarith
    rw [drift,min_eq_right hm] at h3
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (count h i j)) (sub_nonneg.mpr hr)]
  have hq : (q:ℝ) ≤ count h i j := Nat.cast_le.mpr (by omega)
  nlinarith

theorem sharp_constant (b : Blocks m h q w) (hr : base q ≤ R)
    (hs : (4*q-3:ℝ)*(R-base q) ≤ base q) :
    Near m h 0 R (base q) ε ↔ (4*q-3:ℝ)*(R-base q) ≤ ε := by
  rw [stability b hr]
  constructor
  · intro h
    have h1 := h (q-1) (by have := b.pos; omega)
    rw [drift,Nat.cast_sub b.pos,Nat.cast_one,min_eq_right (by
      linarith [(base_id b.pos).2.1])] at h1
    linarith
  intro h k hk
  have h1 : (k:ℝ)+1 ≤ q := by exact_mod_cast hk
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right
    (by linarith : (1+4*k:ℝ) ≤ 4*q-3) (sub_nonneg.mpr hr)).trans h)

end
end Recovery
