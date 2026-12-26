import Small

/-! Equivalence to deleting arbitrary subcapacities until the support
is bipartite. A whole-edge deletion always attains the minimum. -/

namespace OddCut
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A B : V → V → ℝ}

def Plan (A B : V → V → ℝ) : Prop :=
  Kernel B ∧ (∀ x y, B x y ≤ A x y) ∧ Bip (supp B)

def removed (w : V → ℝ) (A B : V → V → ℝ) : ℝ :=
  avg w (fun x => avg w (fun y => A x y - B x y)) / 2

def keep (A : V → V → ℝ) (b : V → Bool) (x y : V) : ℝ :=
  if b x = b y then 0 else A x y

theorem distance_le_removed (hw : Prob w) (h : Plan A B) :
    distance w A ≤ removed w A B := by
  obtain ⟨_,hle,b,hbip⟩ := h
  refine (distance_le w A b).trans (div_le_div_of_nonneg_right
    (avg_mono hw fun x => avg_mono hw fun y => ?_) (by norm_num))
  by_cases he : b x = b y
  · rw [mono,ite_eq_left he]
    have hz : B x y ≤ 0 := le_of_not_gt fun hpos => hbip x y hpos he
    linarith
  · rw [mono,ite_eq_right he]
    exact sub_nonneg.mpr (hle x y)

omit [Fintype V] in
theorem keep_plan (ha : Kernel A) (b : V → Bool) : Plan A (keep A b) := by
  refine ⟨⟨?_,?_,?_⟩,?_,b,?_⟩
  · intro x y
    simp [keep,ha.symm x y,eq_comm (a := b x)]
  · intro x y
    unfold keep
    split <;> simp [ha.nonneg]
  · intro x y
    unfold keep
    split <;> simp [ha.cap]
  · intro x y
    unfold keep
    split <;> simp [ha.nonneg]
  · intro x y h he
    simp [supp,keep,he] at h

theorem deletion (hw : Prob w) (ha : Kernel A) :
    (∀ B, Plan A B → distance w A ≤ removed w A B) ∧
    ∃ B, Plan A B ∧ removed w A B = distance w A ∧
      ∀ x y, B x y = 0 ∨ B x y = A x y := by
  obtain ⟨b,hb⟩ := distance_attained w A
  refine ⟨fun _ h => distance_le_removed hw h,keep A b,keep_plan ha b,?_,?_⟩
  · have he (x y : V) : A x y - keep A b x y = mono A b x y := by
      by_cases h : b x = b y <;> simp [mono,keep,h]
    simp only [removed,he,← hb,loss]
  · intro x y
    unfold keep
    split <;> simp

end
end OddCut
