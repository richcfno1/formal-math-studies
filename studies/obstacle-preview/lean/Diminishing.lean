import Policies

noncomputable section
namespace Preview
namespace Net
variable {ι : Type*} [Fintype ι] (G : Net ι)
variable {W f g h : ι → ℝ}

/-- A common positive increment has smaller effect at the larger forcing.
Only the two middle solutions must be below the cap at a violation. -/
theorem diminishing (hw : 0 ≤ W) (hf : 0 ≤ f) (hfg : f ≤ g) (hh : 0 ≤ h) :
    G.sol 0 W (g+h) - G.sol 0 W g ≤ G.sol 0 W (f+h) - G.sol 0 W f := by
  apply G.compare
  intro i hi
  simp only [Pi.sub_apply] at hi
  have hf' : f ≤ f+h := fun j => le_add_of_nonneg_right (hh j)
  have hgh : 0 ≤ g+h := fun j => add_nonneg ((hf j).trans (hfg j)) (hh j)
  have h₁ : G.sol 0 W g i < W i := by
    linarith only [hi,G.upper 0 W (g+h) i,G.ordered hw hf' i]
  have h₂ : G.sol 0 W (f+h) i < W i := by
    linarith only [hi,G.upper 0 W (g+h) i,G.ordered hw hfg i]
  have h₃ := (G.half_eq hw hgh i).le.trans (min_le_right ..)
  have h₄ := (G.half_eq hw hf i).le.trans (min_le_right ..)
  have hb := G.below h₂
  simp only [G.mix_sub,Pi.sub_apply,Pi.add_apply] at hb h₃ ⊢
  linarith only [G.below h₁,hb,h₃,h₄]

variable [DecidableEq ι] (D : Data ι)

omit [Fintype ι] in
theorem radius_order {S T : Finset ι} (hST : S ⊆ T) : D.rad T ≤ D.rad S := by
  intro i
  by_cases hi : i ∈ S
  · simp [Data.rad,hi,hST hi]
  simp only [Data.rad,hi,ite_false]
  split
  · exact min_le_left ..
  exact le_rfl

theorem val_antitone : Antitone (G.val D) :=
  fun _ _ hST => G.ordered D.half (radius_order D hST)

omit [Fintype ι] in
/-- Removing the uncertainty from a sensor set is a modular change in radius. -/
theorem radius_identity (S T : Finset ι) :
    D.rad T + (D.rad S - D.rad (S ∪ T)) = D.rad (S ∩ T) := by
  ext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Data.rad,hs,ht]

/-- The residual radius of the minimax solution is submodular at every site. -/
theorem val_submodular (S T : Finset ι) :
    G.val D (S ∪ T) + G.val D (S ∩ T) ≤ G.val D S + G.val D T := by
  have h₁ : D.rad (S ∪ T) ≤ D.rad S := radius_order D Finset.subset_union_left
  have h₂ : D.rad (S ∪ T) ≤ D.rad T := radius_order D Finset.subset_union_right
  have hd : 0 ≤ D.rad S - D.rad (S ∪ T) := fun i => sub_nonneg.mpr (h₁ i)
  have he := G.diminishing D.half (D.rad_nonneg _) h₂ hd
  rw [radius_identity D S T,add_sub_cancel] at he
  intro i
  specialize he i
  simp only [val,Pi.sub_apply,Pi.add_apply] at he ⊢
  linarith

/-- The same new sensor yields at least as much improvement after more observations. -/
theorem val_marginal {S T : Finset ι} {j : ι} (hST : S ⊆ T) (hj : j ∉ T) :
    G.val D S - G.val D (insert j S) ≤ G.val D T - G.val D (insert j T) := by
  have hu : insert j S ∪ T = insert j T := by
    rw [Finset.insert_union,Finset.union_eq_right.mpr hST]
  have hi : insert j S ∩ T = S := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨h|h, ht⟩
      · subst i; contradiction
      · exact h
    exact fun h => ⟨Or.inr h,hST h⟩
  have he := G.val_submodular D (insert j S) T
  rw [hu,hi] at he
  intro i
  specialize he i
  simp only [Pi.add_apply,Pi.sub_apply] at he ⊢
  linarith

end Net
end Preview
