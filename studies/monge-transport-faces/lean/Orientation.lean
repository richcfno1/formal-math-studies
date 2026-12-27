import Probe

/-! The geometry of a compression with one measurement per interior cut.
The shorter prefix selects which of the two off-diagonal cells to probe. -/
namespace Monge

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ} {x y : Cut n m}

noncomputable def target (a : Axis n → ℝ) (b : Axis m → ℝ) (x : Cut n m) : Axis n × Axis m :=
  if skew a b x ≤ 0 then (x.1.castSucc, x.2.succ)
  else (x.1.succ, x.2.castSucc)

noncomputable def entry (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (x y : Cut n m) :=
  ray a b h y (target a b x).1 (target a b x).2

def forward (x y : Cut n m) : Prop :=
  x.1.val ≤ y.1.val ∧ y.2.val ≤ x.2.val

def step (x y : Cut n m) : Prop :=
  (x.1.val + 1 = y.1.val ∧ x.2.val = y.2.val) ∨
  (x.1.val = y.1.val ∧ y.2.val + 1 = x.2.val)

def orderKey (x : Cut n m) : ℕ := x.1.val + x.2.val

def arc (a : Axis n → ℝ) (b : Axis m → ℝ) (x y : Cut n m) : Prop :=
  if skew a b x ≤ 0 then step x y else step y x

theorem gap_one (hh : 0 < h) (ha : ∀ i, h ≤ a i) {i j : Fin n} (hij : i.val < j.val) :
    levels a i + h ≤ levels a j :=
  front_gap a hh ha (show i < j from hij)

theorem gap_two (hh : 0 < h) (ha : ∀ i, h ≤ a i) {i j : Fin n} (hij : i.val+1 < j.val) :
    levels a i + 2*h ≤ levels a j := by
  let t : Fin n := ⟨i.val+1, by omega⟩
  linarith only [gap_one (i := i) (j := t) hh ha (Nat.lt_succ_self _), gap_one (i := t) (j := j) hh ha hij]

theorem forward_gap (ha : Admissible a b h) (hne : y ≠ x) (hf : forward x y) :
    skew a b x + h ≤ skew a b y ∧
      (skew a b y < skew a b x + 2*h → step x y) := by
  unfold skew
  unfold forward at hf
  simp only [Ne, Prod.ext_iff, Fin.ext_iff] at hne
  rcases hf.1.eq_or_lt with he | he
  · have hx : x.1 = y.1 := Fin.ext he
    rw [hx]
    have hy : y.2.val < x.2.val := by omega
    constructor
    · linarith only [gap_one ha.1 ha.2.2 hy]
    · intro hl
      have h1 : ¬ y.2.val + 1 < x.2.val := fun h2 => by
        linarith only [hl, gap_two ha.1 ha.2.2 h2]
      exact Or.inr ⟨he, by omega⟩
  · rcases hf.2.eq_or_lt with he' | he'
    · have hy : y.2 = x.2 := Fin.ext he'
      rw [hy]
      constructor
      · linarith only [gap_one ha.1 ha.2.1 he]
      · intro hl
        have h1 : ¬ x.1.val + 1 < y.1.val := fun h2 => by
          linarith only [hl, gap_two ha.1 ha.2.1 h2]
        exact Or.inl ⟨by omega, he'.symm⟩
    · constructor
      · linarith only [gap_one ha.1 ha.2.1 he, gap_one ha.1 ha.2.2 he', ha.1]
      · intro hl
        exfalso
        linarith only [gap_one ha.1 ha.2.1 he, gap_one ha.1 ha.2.2 he', hl]

theorem ramp_zero {d : ℝ} (hd : h ≤ d) : ramp h d = 0 :=
  max_eq_left (sub_nonpos.mpr (hd.trans (le_max_right ..)))

theorem ramp_positive {d : ℝ} (hd : 0 ≤ d) (hl : d < h) : ramp h d = h - d := by
  rw [ramp, max_eq_right hd, max_eq_right (sub_nonneg.mpr hl.le)]

theorem entry_diag (hh : 0 < h) (a : Axis n → ℝ) (b : Axis m → ℝ) (x : Cut n m) :
    entry a b h x x = h := by
  unfold entry target
  split
  · next hx => simp [ray, ramp, max_eq_left hx, max_eq_right hh.le]
  · next hx =>
    have hn : -skew a b x ≤ 0 := by linarith
    simp [ray, ramp, max_eq_left hn, max_eq_right hh.le]

theorem entry_cases (ha : Admissible a b h) (he : entry a b h x y ≠ 0) :
    (skew a b x ≤ 0 ∧ forward x y ∧ entry a b h x y = ramp h (skew a b y) ∧ skew a b y < h) ∨
    (0 < skew a b x ∧ forward y x ∧ entry a b h x y = ramp h (-skew a b y) ∧ -skew a b y < h) := by
  by_cases hx : skew a b x ≤ 0
  · left
    have hr : entry a b h x y =
        if x.1.val ≤ y.1.val ∧ y.2.val ≤ x.2.val then ramp h (skew a b y)
        else if y.1.val < x.1.val ∧ x.2.val < y.2.val then ramp h (-skew a b y) else 0 := by
      simp [entry, target, hx, ray, Nat.succ_le_iff, Nat.lt_succ_iff]
    rw [hr] at he ⊢
    split at he
    · next hxy =>
      rw [ite_eq_left hxy]
      exact ⟨hx,hxy,rfl,lt_of_not_ge (fun hge => he (ramp_zero hge))⟩
    · split at he
      · next hy =>
        exfalso
        apply he
        apply ramp_zero
        unfold skew at hx ⊢
        linarith only [hx, ha.1, gap_one ha.1 ha.2.1 hy.1, gap_one ha.1 ha.2.2 hy.2]
      · exact (he rfl).elim
  · right
    have hr : entry a b h x y =
        if x.1.val < y.1.val ∧ y.2.val < x.2.val then ramp h (skew a b y)
        else if y.1.val ≤ x.1.val ∧ x.2.val ≤ y.2.val then ramp h (-skew a b y) else 0 := by
      simp [entry, target, hx, ray, Nat.succ_le_iff, Nat.lt_succ_iff]
    rw [hr] at he ⊢
    split at he
    · next hy =>
      exfalso
      apply he
      apply ramp_zero
      unfold skew at hx ⊢
      linarith only [hx, ha.1, gap_one ha.1 ha.2.1 hy.1, gap_one ha.1 ha.2.2 hy.2]
    · next hn =>
      rw [ite_eq_right hn]
      split at he
      · next hxy =>
        rw [ite_eq_left hxy]
        exact ⟨lt_of_not_ge hx,hxy,rfl,lt_of_not_ge (fun hge => he (ramp_zero hge))⟩
      · exact (he rfl).elim

end Monge
