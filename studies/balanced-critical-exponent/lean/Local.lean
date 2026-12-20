import Copy

namespace Balance

open Finset
open scoped Classical
noncomputable section

/-- Odd d = 2n+3 uses two rare colours, even d = 2n+4 uses three. -/
def Shape (g : Palette) (q : ℕ) : Prop :=
  (g.a = 2 ∧ q = g.n+2) ∨ (g.a = 3 ∧ q = g.n)

def Tuned (g : Palette) (q : ℕ) (t : ℝ) : Prop :=
  Shape g q ∧ 0 < t ∧ t < 1 ∧
    2*(g.n : ℝ)+3 ≤ g.a*(q+t-1) ∧
    (g.a = 2 → t ≤ |(g.n : ℝ)+1-(2*g.n-1)*t|)

namespace Copy
variable {g : Palette} {q : ℕ} {c : Clock} {i p r : ℕ}

theorem jumps (h : Copy g c i p r) (ha : 0 < c.da i r) :
    g.a ≤ c.da i p := by
  obtain ⟨hd,he⟩ := h.rare ha
  apply Nat.le_of_dvd _ hd
  by_contra! z
  replace z := Nat.eq_zero_of_le_zero z
  rw [z] at he
  have e : (1 : ℝ) ≤ p := by exact_mod_cast h.pos
  push_cast at he
  linarith [(abs_lt.mp he).2]

theorem ordinary_pos (h : Copy g c i p r) (hb : 0 < c.db i r) : 0 < c.db i p := by
  by_contra! hn
  have z : c.da i p = p := by have := c.da_db i p; omega
  have t : (1 : ℝ) ≤ p := by exact_mod_cast h.pos
  obtain ⟨j,hj,zj⟩ : ∃ j < r, ¬ c.tick (i+j) := by
    by_contra! h'
    have e (k : ℕ) (hk : k ≤ r) : c.B (i+k) = c.B i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc,← ih (by omega)]
        exact ((c.step (i+k)).resolve_right (by have := h' k hk; tauto)).2
    unfold Clock.db at hb
    have := e r le_rfl
    omega
  have u := h.phase_shift j hj.le
  have f := (c.phase_bounds (i+j+1)).2
  rw [c.phase_add] at f
  have da : c.da (i+j) 1 = 0 := by
    have := ((c.step (i+j)).resolve_left (by tauto)).2.1
    unfold Clock.da
    omega
  rw [da] at f
  push_cast at f
  rw [z] at u
  nlinarith [c.large,(c.phase_bounds (i+p+j)).1]

theorem two_or_single (h : Copy g c i p r) {t : ℝ} (tune : Tuned g q t)
    (pace : c.y = q+t) (hb : c.db i r < 2) : g.D*r ≤ p := by
  obtain ⟨sh,t0,t1,limit,_⟩ := tune
  rw [← pace] at limit
  have hn := g.hn
  have ha := g.ha
  have hr : r ≤ 2 := by
    by_contra! big
    have z := c.no_two i 3 (by decide)
    have := c.da_db i 3
    have := c.b_mono (show i+3 ≤ i+r by omega)
    have := c.db_add i r
    have := c.db_add i 3
    omega
  have dp : g.D = 2*g.n+g.a-1 := by unfold Palette.D Palette.d; omega
  by_cases az : c.da i r = 0
  · have := c.da_db i r
    by_cases rp : r = 0
    · simp [rp]
    have r1 : r = 1 := by omega
    have lb := le_trans (g.stride_min (c.B i + 0))
      (Nat.le_of_dvd (h.ordinary_pos (by omega)) (h.ordinary 0 (by omega)))
    rw [r1,mul_one,dp]
    by_contra! bad
    have e := (abs_lt.mp (h.pure az)).2
    have count : (p : ℝ) = c.da i p + (c.db i p : ℝ) := by exact_mod_cast (c.da_db i p).symm
    rw [r1,pace,count] at e
    push_cast at e
    have ax := c.da_db i p
    have low : 2*(g.n : ℝ) ≤ c.db i p := by exact_mod_cast lb
    have hn' : (4 : ℝ) ≤ g.n := by exact_mod_cast hn
    rcases sh with ⟨a,eq⟩|⟨a,eq⟩
    · have z : c.da i p = 0 := by omega
      rw [eq,z] at e
      push_cast at e
      linarith
    · have z : (c.da i p : ℝ) ≤ 1 := by exact_mod_cast (show c.da i p ≤ 1 by omega)
      rw [eq] at e
      nlinarith
  have ar : 0 < c.da i r := by omega
  have lb := h.jumps ar
  have e := abs_lt.mp (h.rare ar).2
  have e' : 2*(g.n : ℝ)+3 ≤ c.da i p * (c.y - 1) :=
    limit.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lb) (by linarith [c.large]))
  have lb' : (g.a : ℝ) ≤ c.da i p := by exact_mod_cast lb
  by_cases rp : r ≤ 1
  · have w : 2*g.n+g.a ≤ p := by
      have : 2*(g.n : ℝ)+g.a ≤ p := by linarith
      exact_mod_cast this
    rw [dp]
    have z := Nat.mul_le_mul_left (2*g.n+g.a-1) rp
    omega
  have rz : r = 2 := by omega
  have := c.da_db i r
  have := c.no_two i r (by omega)
  obtain ⟨k,hk⟩ := h.ordinary 0 (by omega)
  have high : 2*g.n+2 < c.db i p := by
    have z : (p : ℝ) = c.da i p + (c.db i p : ℝ) := by exact_mod_cast (c.da_db i p).symm
    have : 2*(g.n : ℝ)+2 < c.db i p := by linarith
    exact_mod_cast this
  have lk : 2 ≤ k := by
    have : g.stride (c.B i+0) ≤ 2*g.n+2 := by unfold Palette.stride; split <;> omega
    by_contra! bad
    have := Nat.mul_le_mul_left (g.stride (c.B i+0)) (show k ≤ 1 by omega)
    omega
  have large := Nat.mul_le_mul (g.stride_min (c.B i+0)) lk
  rw [← hk] at large
  have := c.da_db i p
  rw [rz,dp]
  rcases sh with ⟨a,_⟩|⟨a,eq⟩
  · omega
  by_contra! bad
  have z : c.da i p = 3 := by omega
  rw [z,pace,eq] at e
  push_cast at e
  have low : 4*(g.n : ℝ)+3 ≤ p := by exact_mod_cast (show 4*g.n+3 ≤ p by omega)
  have hn' : (4 : ℝ) ≤ g.n := by exact_mod_cast hn
  linarith

end Copy

namespace Copy
variable {g : Palette} {q : ℕ} {c : Clock} {i p r : ℕ}

theorem first_range (h : Copy g c i p r) {t : ℝ} (tune : Tuned g q t)
    (pace : c.y = q+t) (hb : 2 ≤ c.db i r) (small : p < g.D*r) :
    q ≤ r ∧ 0 < c.da i r := by
  obtain ⟨sh,t0,t1,limit,corner⟩ := tune
  have hr : 0 < r := by have := c.da_db i r; omega
  have bpos := h.ordinary_pos (show 0 < c.db i r by omega)
  have lb := Nat.le_of_dvd bpos (h.both hb)
  have pair := c.da_db i p
  have pure : c.da i r = 0 → r ≤ q := by
    intro z
    have e := h.pure z
    rw [pace] at e
    by_contra! bad
    have : (q : ℝ)+1 ≤ r := by exact_mod_cast bad
    linarith [abs_nonneg ((p : ℝ) - c.da i p * ((q : ℝ)+t))]
  by_contra! bad
  have rq : r ≤ q := by
    by_contra! e
    exact (Nat.not_le.mpr e) (pure (Nat.eq_zero_of_le_zero (bad e.le)))
  have top := lt_of_lt_of_le small (Nat.mul_le_mul_left g.D rq)
  have hn := g.hn
  have low : (4 : ℝ) ≤ g.n := by exact_mod_cast hn
  rcases sh with ⟨a,eq⟩|⟨a,eq⟩
  · have D : g.D = 2*g.n+1 := by unfold Palette.D Palette.d; omega
    have up : c.db i p < g.M * 2 := by
      rw [D,eq] at top
      unfold Palette.M
      nlinarith
    obtain ⟨j,hj⟩ := h.both hb
    have k : j = 1 := by
      have : j < 2 := Nat.lt_of_mul_lt_mul_left (hj ▸ up)
      by_contra! z
      have : j = 0 := by omega
      rw [this,mul_zero] at hj
      omega
    rw [k,mul_one] at hj
    have count : (p : ℝ) = c.da i p + 2*(g.n : ℝ)*(g.n+1) := by
      have z : p = c.da i p + 2*g.n*(g.n+1) := by unfold Palette.M at hj; omega
      exact_mod_cast z
    rw [eq] at pace
    push_cast at pace
    have ll : g.n < c.da i p := by
      by_contra! e
      have e' : (c.da i p : ℝ) ≤ g.n := by exact_mod_cast e
      have z := (abs_lt.mp (c.span i p)).2
      rw [pace] at z
      nlinarith [mul_le_mul_of_nonneg_left e' (show 0 ≤ (g.n : ℝ) by positivity),
        mul_le_mul_of_nonneg_left e' t0.le]
    have qr : q ≤ r := by
      by_contra! e
      have e' := lt_of_lt_of_le small (Nat.mul_le_mul_left g.D
        (show r ≤ g.n+1 by omega))
      rw [D] at e'
      unfold Palette.M at lb
      nlinarith
    have rz := Nat.le_antisymm rq qr
    have z := h.pure (Nat.eq_zero_of_le_zero (bad qr))
    rw [rz,pace,eq] at z
    push_cast at z
    have bound : |(p : ℝ) - c.da i p * ((g.n : ℝ)+2+t)| < t := by linarith
    have t2 : 1 ≤ 2*t := by
      have := limit
      rw [eq,a] at this
      push_cast at this
      linarith
    rcases lt_trichotomy (c.da i p+1) (2*g.n) with l|l|l
    · have w : (c.da i p : ℝ)+1+1 ≤ 2*g.n := by exact_mod_cast l
      have := mul_le_mul_of_nonneg_right w
        (show 0 ≤ (g.n : ℝ)+1+t by positivity)
      nlinarith [(abs_lt.mp bound).2]
    · have w : (c.da i p : ℝ)+1 = 2*g.n := by exact_mod_cast l
      have id : (p : ℝ) - c.da i p * ((g.n : ℝ)+2+t) =
          (g.n : ℝ)+1-(2*g.n-1)*t := by
        linear_combination count - ((g.n : ℝ)+1+t)*w
      rw [id] at bound
      exact not_le.mpr bound (corner a)
    · have w : 2*(g.n : ℝ) ≤ c.da i p := by
        exact_mod_cast (show 2*g.n ≤ c.da i p by omega)
      have := mul_le_mul_of_nonneg_right w
        (show 0 ≤ (g.n : ℝ)+1+t by positivity)
      nlinarith [(abs_lt.mp bound).1]
  · have D : g.D = 2*g.n+2 := by unfold Palette.D Palette.d; omega
    rw [D,eq] at top
    unfold Palette.M at lb
    nlinarith

theorem remaining (h : Copy g c i p r) {t : ℝ} (tune : Tuned g q t)
    (pace : c.y = q+t) (small : p < g.D*r) :
    q ≤ r ∧ g.a ∣ c.da i p ∧ g.M ∣ c.db i p := by
  have hb : 2 ≤ c.db i r := le_of_not_gt fun e =>
    not_le.mpr small (h.two_or_single tune pace e)
  have z := h.first_range tune pace hb small
  exact ⟨z.1,(h.rare z.2).1,h.both hb⟩
end Copy

end
end Balance
