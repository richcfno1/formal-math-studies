import Flows

namespace BarWindow

def Fits (H E : Line) (R : Table) := Shape R ∧ spine R = H ∧ joint R = E
def lo (H E : Line) (i : ℕ) (x : ℤ) := max 0 (x + E i - H (i+1))
def hi (E : Line) (i : ℕ) (x : ℤ) := min x (E i)
def bottom (H E : Line) := propagate H (lo H E)
def top (H E : Line) := propagate H (hi E)
def erode (H E : Line) (R : Table) (s : ℤ) (i d : ℕ) :=
  max (bottom H E i d) (R i d - s)

variable {H E : Line} {R : Table} {s : ℤ}

theorem low_rules (h : Boundary H E) : Contractions H E (lo H E) := by
  intro i
  have := h i
  unfold lo
  refine ⟨by omega,by omega,?_⟩
  intro x y hxy
  omega

theorem high_rules (h : Boundary H E) : Contractions H E (hi E) := by
  intro i
  have := h i
  unfold hi
  refine ⟨by omega,by omega,?_⟩
  intro x y hxy
  omega

theorem extremes {F : Rules} (h : Boundary H E) (hf : Contractions H E F) :
    Fits H E (propagate H F) :=
  ⟨propagated_shape h hf,rfl,funext (propagated_joint hf)⟩

theorem least_fit (h : Boundary H E) : Fits H E (bottom H E) :=
  extremes h (low_rules h)

theorem greatest_fit (h : Boundary H E) : Fits H E (top H E) :=
  extremes h (high_rules h)

theorem fits_boundary (h : Fits H E R) : Boundary H E := by
  rw [← h.2.1, ← h.2.2]
  exact boundary_shape h.1

theorem low_step (i d : ℕ) :
    bottom H E i (d+1) = max 0 (bottom H E (i+1) d + E i - H (i+1)) := rfl

theorem high_step (i d : ℕ) :
    top H E i (d+1) = min (top H E (i+1) d) (E i) := rfl

theorem low_last (h : Boundary H E) (i d : ℕ) :
    bottom H E i (d+1) = max 0 (bottom H E i d + E (i+d) - H (i+d)) := by
  induction d generalizing i with
  | zero =>
    change bottom H E i 1 = max 0 (H i + E i - H i)
    rw [show bottom H E i 1 = E i from propagated_joint (low_rules h) i]
    have := h i
    omega
  | succ d ih =>
    rw [low_step, ih (i+1),low_step i d, show i+1+d=i+(d+1) by omega]
    have := h i
    have := h (i+(d+1))
    omega

theorem end_bounds (h : Fits H E R) (i d : ℕ) :
    R i d - R i (d+1) ≤ H (i+d) - E (i+d) := by
  induction d generalizing i with
  | zero => rw [← h.2.1, ← h.2.2]; exact le_rfl
  | succ d ih =>
    have ht := ih (i+1)
    rw [show i+1+d=i+(d+1) by omega] at ht
    have := h.1.2.2.2 i d
    rw [show d+1+1=d+2 by omega]
    omega

theorem front_bounds (h : Fits H E R) (i d : ℕ) :
    R (i+1) d - R i (d+1) ≤ H (i+1) - E i := by
  have hd := (row_drop h.1 i (Nat.zero_le d)).2
  rw [← h.2.1, ← h.2.2]
  unfold spine joint
  rw [show (0:ℕ)+1=1 by rfl] at hd
  omega

theorem sandwich (h : Fits H E R) (i d : ℕ) :
    bottom H E i d ≤ R i d ∧ R i d ≤ top H E i d := by
  induction d generalizing i with
  | zero =>
    change H i ≤ R i 0 ∧ R i 0 ≤ H i
    rw [← h.2.1]
    exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    rw [low_step,high_step]
    have := front_bounds h i d
    have := h.1.1 i (d+1)
    have := h.1.2.2.1 i d
    have he : R i (d+1) ≤ E i := by
      rw [← h.2.2]
      exact (row_drop h.1 i (Nat.succ_le_succ (Nat.zero_le d))).1
    have := ih (i+1)
    omega

theorem erode_fit (h : Fits H E R) (hs : 0 ≤ s) : Fits H E (erode H E R s) := by
  have hb := least_fit (fits_boundary h)
  refine ⟨⟨fun i d => le_trans (hb.1.1 _ _) (le_max_left _ _),?_,?_,?_⟩,?_,?_⟩
  · intro i d
    exact max_le_max (hb.1.2.1 i d) (sub_le_sub_right (h.1.2.1 i d) _)
  · intro i d
    exact max_le_max (hb.1.2.2.1 i d) (sub_le_sub_right (h.1.2.2.1 i d) _)
  · intro i d
    have h₁ (j e : ℕ) : bottom H E j e ≤ erode H E R s j e := le_max_left _ _
    have h₂ (j e : ℕ) : R j e - s ≤ erode H E R s j e := le_max_right _ _
    have hd := end_bounds h i (d+1)
    rw [show d+1+1=d+2 by omega] at hd
    have hn := hb.1.1 i (d+2)
    conv_lhs => unfold erode
    rcases max_choice (bottom H E i (d+1)) (R i (d+1) - s) with hx | hx <;>
      rcases max_choice (bottom H E (i+1) (d+1)) (R (i+1) (d+1) - s) with hy | hy <;>
      rw [hx,hy]
    · exact (hb.1.2.2.2 i d).trans (add_le_add (h₁ _ _) (h₁ _ _))
    · rw [low_step i d]
      rcases max_choice 0 (bottom H E (i+1) d + E i - H (i+1)) with hz | hz <;> rw [hz]
      · linarith only [hn,h₁ i (d+2),h₂ (i+1) d,h.1.2.1 (i+1) d]
      · linarith only [front_bounds h i (d+1),h₁ (i+1) d,h₂ i (d+2)]
    · rw [low_last (fits_boundary h) (i+1) d,show i+1+d=i+(d+1) by omega]
      rcases max_choice 0 (bottom H E (i+1) d + E (i+(d+1)) - H (i+(d+1))) with hz | hz <;>
        rw [hz]
      · linarith only [hn,h₁ i (d+2),h₂ (i+1) d,h.1.2.2.1 i d]
      · linarith only [hd,h₁ (i+1) d,h₂ i (d+2)]
    · linarith only [h.1.2.2.2 i d,h₂ (i+1) d,h₂ i (d+2)]
  · funext i
    change max (spine (bottom H E) i) (spine R i - s) = _
    rw [hb.2.1,h.2.1]
    omega
  · funext i
    change max (joint (bottom H E) i) (joint R i - s) = _
    rw [hb.2.2,h.2.2]
    omega

theorem erode_add (s t : ℤ) (ht : 0 ≤ t) :
    erode H E (erode H E R s) t = erode H E R (s+t) := by
  funext i d
  unfold erode
  omega

end BarWindow
