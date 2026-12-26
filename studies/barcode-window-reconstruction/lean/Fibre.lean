import Windows

namespace BarWindow

def lower (w : ℕ) (R : Table) :=
  patch w R (bottom (base w R) (edge w R))

def upper (w : ℕ) (R : Table) :=
  patch w R (top (base w R) (edge w R))

def toward (w : ℕ) (R X : Table) (s : ℤ) (i d : ℕ) :=
  max (lower w R i d) (X i d - s)

def centre (w : ℕ) (R : Table) := toward w R (upper w R)
def Near (s : ℤ) (X Y : Table) := ∀ i d, X i d - s ≤ Y i d ∧ Y i d ≤ X i d + s
def Covers (n w : ℕ) (R B : Table) (s : ℤ) :=
  Fibre n w R B ∧ ∀ A, Fibre n w R A → Near s (ranks n A) (ranks n B)

variable {n w : ℕ} {R X Y B : Table} {s : ℤ}

theorem extremal (h : Local n w R) :
    Completion n w R (lower w R) ∧ Completion n w R (upper w R) :=
  ⟨glue h (least_fit (local_boundary h)),glue h (greatest_fit (local_boundary h))⟩

theorem feasible : (∃ B, Fibre n w R B) ↔ Local n w R := by
  constructor
  · rintro ⟨B,h⟩
    exact necessary (fibre_iff.mp h).2
  · intro h
    exact ⟨_,(lift_completion (extremal h).1).1⟩

theorem bounds (h : Completion n w R X) (i d : ℕ) :
    lower w R i d ≤ X i d ∧ X i d ≤ upper w R i d := by
  unfold lower upper patch
  split
  · rw [h.2.2 i d (by omega)]
    exact ⟨le_rfl,le_rfl⟩
  · have := sandwich (tail_fits h) i (d-w)
    unfold tail at this
    rwa [Nat.add_sub_of_le (by omega)] at this

theorem descend (h : Completion n w R X) (hs : 0 ≤ s) :
    Completion n w R (toward w R X s) := by
  have hg := glue (necessary h) (erode_fit (tail_fits h) hs)
  convert hg using 1
  funext i d
  unfold toward lower patch
  split
  · rw [h.2.2 i d (by omega)]
    omega
  · unfold erode tail
    rw [Nat.add_sub_of_le (by omega)]

theorem least_ball (h : Completion n w R X) (hs : 0 ≤ s) :
    Completion n w R (toward w R X s) ∧ Near s X (toward w R X s) ∧
    ∀ Y, Completion n w R Y → Near s X Y → ∀ i d, toward w R X s i d ≤ Y i d := by
  refine ⟨descend h hs,?_,?_⟩
  · intro i d
    have := bounds h i d
    unfold toward
    omega
  · intro Y hy hn i d
    exact max_le (bounds hy i d).1 (hn i d).1

theorem path_realized (h : Local n w R) (hs : 0 ≤ s) :
    Fibre n w R (decode (centre w R s)) ∧ ranks n (decode (centre w R s)) = centre w R s :=
  lift_completion (descend (extremal h).2 hs)

theorem attainable (h : Local n w R) (i d : ℕ) (z : ℤ) :
    (∃ B, Fibre n w R B ∧ ranks n B i d = z) ↔
      lower w R i d ≤ z ∧ z ≤ upper w R i d := by
  constructor
  · rintro ⟨B,hb,rfl⟩
    exact bounds (fibre_iff.mp hb).2 i d
  · rintro ⟨hl,hu⟩
    obtain ⟨hb,he⟩ := path_realized h (sub_nonneg.mpr hu)
    refine ⟨_,hb,?_⟩
    rw [he,centre,toward]
    omega

theorem covers_iff (h : Local n w R) :
    Covers n w R B s ↔ Fibre n w R B ∧
      ∀ i d, upper w R i d - s ≤ ranks n B i d ∧ ranks n B i d ≤ lower w R i d + s := by
  constructor
  · rintro ⟨hb,hc⟩
    obtain ⟨hl,el⟩ := lift_completion (extremal h).1
    obtain ⟨hu,eu⟩ := lift_completion (extremal h).2
    have hal := hc _ hl
    have hau := hc _ hu
    rw [el] at hal
    rw [eu] at hau
    exact ⟨hb,fun i d => ⟨(hau i d).1,(hal i d).2⟩⟩
  · rintro ⟨hb,hc⟩
    refine ⟨hb,?_⟩
    intro A ha i d
    have := bounds (fibre_iff.mp ha).2 i d
    have := hc i d
    omega

theorem minimax (h : Local n w R) (hs : 0 ≤ s) :
    (∃ B, Covers n w R B s) ↔ ∀ i d, upper w R i d - lower w R i d ≤ 2*s := by
  constructor
  · rintro ⟨B,hb⟩ i d
    have := ((covers_iff h).mp hb).2 i d
    omega
  · intro hw
    obtain ⟨hb,he⟩ := path_realized h hs
    refine ⟨_,(covers_iff h).mpr ⟨hb,?_⟩⟩
    intro i d
    have := hw i d
    rw [he,centre,toward]
    omega

theorem least_centre (h : Local n w R) (hs : 0 ≤ s) (hB : Covers n w R B s) :
    Covers n w R (decode (centre w R s)) s ∧ ∀ i d, centre w R s i d ≤ ranks n B i d := by
  obtain ⟨hb,he⟩ := path_realized h hs
  have ht := ((covers_iff h).mp hB).2
  refine ⟨(covers_iff h).mpr ⟨hb,?_⟩,?_⟩
  · intro i d
    have := ht i d
    rw [he,centre,toward]
    omega
  · intro i d
    exact max_le (bounds (fibre_iff.mp hB.1).2 i d).1 (ht i d).1

end BarWindow
