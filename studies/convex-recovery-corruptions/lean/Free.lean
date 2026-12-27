import Distance

/-! Free spacing, forced repetitions and attainment with distinct sites. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

variable {ε : ℝ}

def base (q : ℕ) : ℝ := 1/(4*q-2:ℝ)

theorem zero_spacing (m : ℕ) : Spacing m 0 :=
  ⟨le_rfl,zero_le_one,by simp⟩

theorem base_id (hq : 0 < q) : 0 < base q ∧ (4*q-2:ℝ)*base q = 1 ∧ base q ≤ 1/2 := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hd : (0:ℝ) < 4*q-2 := by linarith
  unfold base
  exact ⟨one_div_pos.mpr hd,by field_simp,(div_le_iff₀ hd).mpr (by linarith)⟩

theorem radius_zero (hq : 0 < q) (h w : ℕ) : radius h q w 0 = base q := by
  have hb := (base_id hq).1
  unfold base at hb ⊢
  simp only [radius,mul_zero,add_zero,zero_div,max_eq_right hb.le]

theorem Grid.sep (hx : Grid m x) : Separated m x 0 := by
  intro i j hij hj
  simpa using sub_nonneg.mpr (hx.mono hij hj)

theorem free_iff (b : Blocks m (u+v+v+1) q w) (hr : 0 ≤ r) :
    (∃ x, Grid m x ∧ Recover (range m) x (fun _ => r) u v R) ↔ r+base q ≤ R := by
  rw [← radius_zero b.pos (u+v+v+1) w,← design_iff b (zero_spacing m) hr]
  exact ⟨fun ⟨x,hx,hc⟩ => ⟨x,hx,hx.sep,hc⟩,fun ⟨x,hx,_,hc⟩ => ⟨x,hx,hc⟩⟩

theorem forced (b : Blocks m h q w) (p : Plan m h 0 (base q) x)
    (hw : w ≤ j) (hj : j < h) (hk : k < q) :
    x (j+k*h) = (1+4*k)*base q := by
  have hp := pinned b p.sep p.layout hw hj hk
  unfold anchor slack at hp
  linarith [(base_id b.pos).2.1]

def Distinct (m : ℕ) (x : ℕ → ℝ) := ∀ ⦃i j⦄, i < j → j < m → x i < x j

def Strictly (m u v : ℕ) (r R : ℝ) : Prop :=
  ∃ x, Grid m x ∧ Distinct m x ∧ Recover (range m) x (fun _ => r) u v R

theorem Separated.distinct (hs : Separated m x τ) (ht : 0 < τ) : Distinct m x := by
  intro i j hij hj
  exact sub_pos.mp ((mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hij)) ht).trans_le (hs hij.le hj))

theorem small_spacing (b : Blocks m h q w) (he : 0 < ε) :
    ∃ τ, 0 < τ ∧ Spacing m τ ∧ radius h q w τ ≤ base q + ε ∧
      (h = w+1 → radius h q w τ ≤ base q) := by
  let τ := min (base q) ε / m
  have hsize := b.size
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast b.pos
  obtain ⟨hb,hb',hb''⟩ := base_id b.pos
  have hp : (0:ℝ) < m := by linarith
  have ht : 0 < τ := div_pos (lt_min hb he) hp
  have htm : m*τ = min (base q) ε := by dsimp [τ];field_simp
  have h1 : m*τ ≤ base q := htm.trans_le (min_le_left _ _)
  have h2 : m*τ ≤ ε := htm.trans_le (min_le_right _ _)
  have h3 : τ ≤ 1 := by nlinarith
  have h4 : (h:ℝ)*τ ≤ m*τ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b.size.2) ht.le
  refine ⟨τ,ht,⟨ht.le,h3,by linarith⟩,?_,?_⟩
  · refine (radius_iff b.pos).mpr ⟨by linarith,by linarith,?_⟩
    unfold slack
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) ht.le]
  intro hw
  refine (radius_iff b.pos).mpr ⟨by linarith,by linarith,?_⟩
  rw [slack,hw,Nat.cast_add,Nat.cast_one]
  linarith

theorem distinct_iff (b : Blocks m (u+v+v+1) q w) (hr : 0 ≤ r) :
    Strictly m u v r R ↔ r+base q < R ∨ (r+base q = R ∧ u+v+v+1 = w+1) := by
  constructor
  · rintro ⟨x,hx,hd,hc⟩
    rcases ((free_iff b hr).mp ⟨x,hx,hc⟩).lt_or_eq with h|h
    · exact Or.inl h
    refine Or.inr ⟨h,?_⟩
    subst R
    have p : Plan m (u+v+v+1) 0 (base q) x :=
      ⟨hx,hx.sep,(stride hx b.size.2 hr).mp hc⟩
    have hw := b.rem
    have hm := b.size
    by_contra! hn
    have h1 := forced b p (le_refl w) hw b.pos
    have h2 := forced b p (show w ≤ w+1 by omega) (by omega) b.pos
    simp only [zero_mul,Nat.add_zero] at h1 h2
    linarith [hd (show w < w+1 by omega) (by omega)]
  intro h
  have h1 : ∃ τ, 0 < τ ∧ CanDo m u v r τ R := by
    rcases h with h|⟨h,hw⟩
    · obtain ⟨τ,hτ,hs,hb,_⟩ := small_spacing b (show 0 < R-(r+base q) by linarith)
      exact ⟨τ,hτ,(design_iff b hs hr).mpr (by linarith)⟩
    obtain ⟨τ,hτ,hs,_,hb⟩ := small_spacing b zero_lt_one
    exact ⟨τ,hτ,(design_iff b hs hr).mpr (by linarith [hb hw])⟩
  obtain ⟨τ,hτ,x,hx,hs,hc⟩ := h1
  exact ⟨x,hx,hs.distinct hτ,hc⟩

end
end Recovery
