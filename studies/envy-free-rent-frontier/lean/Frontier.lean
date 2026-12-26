import Grid

/-! Sharp discrepancy between the rational and the integer total tests. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] {W : V → V → ℤ} {l u : V → ℤ} {T : ℤ}

def Integral (W : V → V → ℤ) (l u : V → ℤ) (T : ℤ) : Prop :=
  ∃ x, Supports W x ∧ Inside l u x ∧ total x = T

def Tolerance (W : V → V → ℤ) (a : ℕ) : Prop :=
  ∀ l u : V → ℤ, 0 ≤ l → ∀ T, Fractional W l u T →
    ∃ x, Supports W x ∧ Inside l u x ∧ |total x - T| ≤ a

theorem emulation {A B : V → V → ℤ}
    (h : ∀ x, Supports A x → Supports B x) (hg : GapsAtMost B 1)
    (hl : 0 ≤ l) (hf : Fractional A l u T) : Integral B l u T := by
  obtain ⟨x,y,hlx,hxy,hyu,hx,hy,ha,hb⟩ := grid_bracket hf
  have hxi : Inside l u x := ⟨hlx,hxy.trans hyu⟩
  rcases ha.eq_or_lt with he | ht
  · exact ⟨_, h _ hx,hxi,he⟩
  obtain ⟨a,b,_,hbi,_,hbs,h₁,h₂,h₃⟩ :=
    hg l u hl _ _ hxi ⟨hlx.trans hxy,hyu⟩ (h _ hx) (h _ hy) T ht hb
  exact ⟨_,hbs,hbi,by omega⟩

theorem gaps_tolerance {a : ℕ} (hg : GapsAtMost W (2*a + 1)) : Tolerance W a := by
  intro l u hl T hf
  obtain ⟨x,y,hlx,hxy,hyu,hx,hy,ha,hb⟩ := grid_bracket hf
  have hxi : Inside l u x := ⟨hlx,hxy.trans hyu⟩
  rcases ha.eq_or_lt with he | ht
  · exact ⟨_, hx,hxi,by simp [he]⟩
  obtain ⟨z,w,hzi,hwi,hz,hw,h₁,h₂,h₃⟩ :=
    hg l u hl _ _ hxi ⟨hlx.trans hxy,hyu⟩ hx hy T ht hb
  by_cases h : T - total z ≤ a
  · exact ⟨_,hz,hzi,by rw [abs_le]; omega⟩
  · exact ⟨_,hw,hwi,by rw [abs_le]; omega⟩

theorem fractional_close :
    Fractional W l u T ↔ Fractional (close W) l u T := by
  constructor <;> intro h
  · obtain ⟨x,y,hl,hxy,hu,hx,hy,ha,hb⟩ := grid_bracket h
    exact interpolate ((close_iff _).mpr hx) ((close_iff _).mpr hy) hxy hl hu ha hb
  · obtain ⟨x,y,hl,hxy,hu,hx,hy,ha,hb⟩ := grid_bracket h
    exact interpolate ((close_iff _).mp hx) ((close_iff _).mp hy) hxy hl hu ha hb

theorem tolerance_zero :
    Tolerance W 0 ↔ ∀ l u : V → ℤ, 0 ≤ l → ∀ T, Fractional W l u T → Integral W l u T := by
  simp only [Tolerance, Integral, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero]

variable [Nonempty V]

/-- The exact worst-case loss from quantizing the total, over all nonnegative
price boxes admitting a rational solution. -/
theorem tolerance_iff (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) (a : ℕ) :
    Tolerance W a ↔ Bounded (close W) (2*a+1) := by
  have hc := close_valid hz hn
  refine ⟨fun h i => ?_, fun h => gaps_tolerance (gaps_close.mpr ((gaps_iff hc).mpr h))⟩
  obtain ⟨x,y,hx,hxy,hs,hs',hd,honly⟩ := isolate hc i
  by_contra! hlarge
  let t := total x + a + 1
  have hf : Fractional W x y t :=
    interpolate ((close_iff _).mp hs) ((close_iff _).mp hs') hxy le_rfl le_rfl
      (by unfold t; omega) (by unfold t; omega)
  obtain ⟨z,hz',hi,hclose⟩ := h x y hx t hf
  unfold t at hclose
  rw [abs_le] at hclose
  rcases honly z hi ((close_iff _).mpr hz') with rfl | rfl <;> omega

theorem no_loss_iff (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) :
    (∀ l u : V → ℤ, 0 ≤ l → ∀ T, Fractional W l u T → Integral W l u T) ↔
    ∃ p, Strict W (Fintype.card V) p := by
  rw [← tolerance_zero, tolerance_iff hz hn, ← grid_iff hz hn,
    gaps_close, gaps_iff (close_valid hz hn)]

/-- Allowing one extra cent of slack on each comparison suffices to keep
the target total exact. The guarantee applies to heterogeneous relaxations. -/
theorem relax_one {A B : V → V → ℤ} (hz : ∀ i, B i i = 0)
    (h : ∀ i j, i ≠ j → A i j < B i j) (hl : 0 ≤ l)
    (hf : Fractional A l u T) : Integral B l u T := by
  have sub : ∀ x, Supports A x → Supports B x := by
    intro x hx i j
    by_cases hij : i = j
    · simp [hij,hz]
    · exact (hx i j).trans (h i j hij).le
  obtain ⟨x,_,_,_,_,hx,_⟩ := grid_bracket hf
  have hs : Strict B 1 x := by
    intro i j hij
    rw [one_mul]
    exact lt_of_le_of_lt (hx i j) (h i j hij)
  have hn := close_nonneg (sub x hx)
  have hc := close_valid hz hn
  have hb := strict_bounded hc (by decide : (0 : ℤ) < 1) (sweep_strict hs (by decide) _ hn)
  exact emulation sub (gaps_close.mpr (bounded_gaps hc hb)) hl hf

variable [DecidableEq V]

/-- A rational plan with reserve r+1 admits a cent plan with reserve r
and the same hard total. Robustness concerns integral reports in rowwise
L1 balls. -/
theorem robust_discount {r : ℤ} (hr : 0 ≤ r) (v : V → V → ℤ) (hl : 0 ≤ l)
    (hf : Fractional (margin v (r+1)) l u T) :
    ∃ x, Robust v r x ∧ Inside l u x ∧ total x = T := by
  simp only [robust_iff hr]
  refine relax_one (B := margin v r) (fun i => by simp [margin]) ?_ hl hf
  intro i j hij
  simp only [margin, ite_eq_right hij]
  omega

end Rent
