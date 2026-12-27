import Envelopes

namespace BarWindow

def tail (w : ℕ) (R : Table) (i d : ℕ) := R i (w+d)
def base (w : ℕ) (R : Table) := spine (tail w R)
def edge (w : ℕ) (R : Table) := joint (tail w R)
def patch (w : ℕ) (R X : Table) (i d : ℕ) :=
  if d < w then R i d else X i (d-w)

def Matches (w : ℕ) (R X : Table) := ∀ i d, d ≤ w+1 → X i d = R i d
def Completion (n w : ℕ) (R X : Table) := Cut n X ∧ Shape X ∧ Matches w R X
def Fibre (n w : ℕ) (R B : Table) := Barcode n B ∧ Matches w R (ranks n B)

/-- Only test inequalities all of whose entries have been observed. -/
def Local (n w : ℕ) (R : Table) :=
  (∀ i d, d ≤ w+1 → n ≤ i+d → R i d = 0) ∧
  (∀ i d, d ≤ w+1 → 0 ≤ R i d) ∧
  (∀ i d, d ≤ w → R i (d+1) ≤ R i d ∧ R i (d+1) ≤ R (i+1) d) ∧
  ∀ i d, d < w → R i (d+1) + R (i+1) (d+1) ≤ R (i+1) d + R i (d+2)

variable {n w : ℕ} {R X Y B : Table}

theorem fibre_iff : Fibre n w R B ↔ Barcode n B ∧ Completion n w R (ranks n B) :=
  ⟨fun h => ⟨h.1,ranks_cut h.1.1,shape_ranks h.1,h.2⟩, fun h => ⟨h.1,h.2.2.2⟩⟩

theorem lift_completion (h : Completion n w R X) :
    Fibre n w R (decode X) ∧ ranks n (decode X) = X := by
  refine ⟨⟨decode_valid h.1 h.2.1,?_⟩,reconstruct h.1⟩
  rw [reconstruct h.1]
  exact h.2.2

theorem necessary (h : Completion n w R X) : Local n w R := by
  have hm := h.2.2
  refine ⟨fun i d hd hid => (hm i d hd).symm.trans (h.1 i d hid),?_,?_,?_⟩
  · intro i d hd
    rw [← hm i d hd]
    exact h.2.1.1 i d
  · intro i d hd
    rw [← hm i (d+1) (by omega),← hm i d (by omega),← hm (i+1) d (by omega)]
    exact ⟨h.2.1.2.1 i d,h.2.1.2.2.1 i d⟩
  · intro i d hd
    rw [← hm i (d+1) (by omega),← hm (i+1) (d+1) (by omega),← hm (i+1) d (by omega),
      ← hm i (d+2) (by omega)]
    exact h.2.1.2.2.2 i d

theorem local_boundary (h : Local n w R) : Boundary (base w R) (edge w R) :=
  fun i => ⟨h.2.1 i (w+1) le_rfl,h.2.2.1 i w le_rfl⟩

theorem tail_fits (h : Completion n w R X) : Fits (base w R) (edge w R) (tail w X) := by
  refine ⟨⟨fun i d => h.2.1.1 i (w+d),fun i d => h.2.1.2.1 i (w+d),
    fun i d => h.2.1.2.2.1 i (w+d),fun i d => h.2.1.2.2.2 i (w+d)⟩,
    funext fun i => h.2.2 i w (by omega),funext fun i => h.2.2 i (w+1) le_rfl⟩

theorem tail_cut (h : Cut n X) : Cut (n-w) (tail w X) :=
  fun i d hd => h i (w+d) (by omega)

theorem fits_cut (h : Local n w R) (hx : Fits (base w R) (edge w R) X) :
    Cut (n-w) X := by
  intro i d hd
  have ha := sandwich hx i d
  have hb := hx.1.1 i d
  have hc : ∀ j, n-w ≤ j → base w R j = 0 :=
    fun j hj => h.1 j w (by omega) (by omega)
  have := propagated_cut hc (high_rules (local_boundary h)) i d hd
  unfold top at ha
  omega

theorem patch_eq (R X : Table) (i w d : ℕ) (hd : w ≤ d) :
    patch w R X i d = X i (d-w) := ite_eq_right (by omega)

theorem patch_matches (hx : Fits (base w R) (edge w R) X) :
    Matches w R (patch w R X) := by
  intro i d hd
  by_cases h : d < w
  · exact ite_eq_left h
  rw [patch_eq _ _ _ _ _ (by omega)]
  rcases show d = w ∨ d = w+1 by omega with rfl | rfl
  · rw [Nat.sub_self]
    exact congrFun hx.2.1 i
  · rw [show w+1-w=1 by omega]
    exact congrFun hx.2.2 i

theorem patch_back (h : Matches w R X) : patch w R (tail w X) = X := by
  funext i d
  unfold patch tail
  split
  · exact (h i d (by omega)).symm
  · rw [Nat.add_sub_of_le (by omega)]

theorem glue (h : Local n w R) (hx : Fits (base w R) (edge w R) X) :
    Completion n w R (patch w R X) := by
  have hm := patch_matches hx
  refine ⟨?_,⟨?_,?_,?_,?_⟩,hm⟩
  · intro i d hd
    by_cases hl : d < w
    · rw [hm i d (by omega),h.1 i d (by omega) hd]
    rw [patch_eq _ _ _ _ _ (by omega)]
    exact fits_cut h hx i _ (by omega)
  · intro i d
    by_cases hl : d < w
    · rw [hm i d (by omega)]
      exact h.2.1 i d (by omega)
    rw [patch_eq _ _ _ _ _ (by omega)]
    exact hx.1.1 _ _
  · intro i d
    by_cases hl : d < w
    · rw [hm i (d+1) (by omega),hm i d (by omega)]
      exact (h.2.2.1 i d (by omega)).1
    rw [patch_eq _ _ _ _ (d+1) (by omega),patch_eq _ _ _ _ d (by omega),
      show d+1-w=d-w+1 by omega]
    exact hx.1.2.1 i _
  · intro i d
    by_cases hl : d < w
    · rw [hm i (d+1) (by omega),hm (i+1) d (by omega)]
      exact (h.2.2.1 i d (by omega)).2
    rw [patch_eq _ _ _ _ (d+1) (by omega),patch_eq _ _ _ _ d (by omega),
      show d+1-w=d-w+1 by omega]
    exact hx.1.2.2.1 i _
  · intro i d
    by_cases hl : d < w
    · rw [hm i (d+1) (by omega),hm (i+1) (d+1) (by omega),hm (i+1) d (by omega),
        hm i (d+2) (by omega)]
      exact h.2.2.2 i d hl
    rw [patch_eq _ _ i _ (d+1) (by omega),patch_eq _ _ (i+1) _ (d+1) (by omega),
      patch_eq _ _ _ _ d (by omega),patch_eq _ _ _ _ (d+2) (by omega),
      show d+1-w=d-w+1 by omega,show d+2-w=d-w+2 by omega]
    exact hx.1.2.2.2 i _

theorem representations : Completion n w R X ↔ Local n w R ∧
    ∃ F, Contractions (base w R) (edge w R) F ∧
      patch w R (propagate (base w R) F) = X := by
  constructor
  · intro h
    have ht := tail_fits h
    have hc := tail_cut (w := w) h.1
    refine ⟨necessary h,extend (n-w) (tail w X),?_,?_⟩
    · rw [← ht.2.1,← ht.2.2]
      exact extend_rules hc ht.1
    · rw [← ht.2.1, extend_reconstruct hc ht.1,patch_back h.2.2]
  · rintro ⟨h,F,hf,rfl⟩
    exact glue h (extremes (local_boundary h) hf)

end BarWindow
