import Sensitivity

/-! Sharpness of the modulus. Both encouragement arms display the same
binary data. Changing the defier fraction changes the lower endpoint twice as fast. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


def atom (i : Level 1) (s : ℝ) : Marg 1 := fun j => if j = i then s else 0

def binary (f : ℝ) : Data 1 :=
  ⟨atom 1 (1/2),atom 1 (1/2),atom 0 (1/2),atom 0 (1/2),f,f⟩

def corner (i j : Level 1) (s : ℝ) : Tab 1 := extreme (atom i s) j

theorem atom_total (i : Level 1) (s : ℝ) : total (atom i s) = s := by simp [total,atom]

theorem atom_sub (i : Level 1) (s : ℝ) : atom i (1/2) - atom i (1/2-s) = atom i s := by
  funext j; simp only [atom,Pi.sub_apply]; split <;> ring

theorem atom_nn (i : Level 1) {s : ℝ} (h : 0 ≤ s) (j : Level 1) : 0 ≤ atom i s j := by
  unfold atom; split <;> simp [h]

theorem binary_valid (f : ℝ) : Valid (binary f) := by
  have h : (0:ℝ) ≤ 1/2 := by linarith
  refine ⟨atom_nn _ h,atom_nn _ h,atom_nn _ h,atom_nn _ h,?_,?_⟩ <;>
    simp only [binary,atom_total] <;> ring

theorem corner_col (i j : Level 1) (s : ℝ) : col (corner i j s) = atom j s := by
  funext k
  by_cases h : k = j <;> simp [col,corner,extreme,atom,h]

theorem corner_cost (i j : Level 1) (s : ℝ) :
    loss (gain 1 0) (corner i j s) = if j.val < i.val then s else 0 := by
  have he (k : Level 1) : gain 1 0 k = k.val := by unfold gain; omega
  rw [loss,sum_eq_single i]
  · rw [pre,sum_eq_single j]
    · simp [corner,extreme,atom,he]
    · intro k _ h; simp [corner,extreme,h]
    · simp
  · intro k _ h; simp [pre,corner,extreme,atom,h]
  · simp

theorem binary_fit {f : ℝ} (hf : 0 ≤ f) (hh : f ≤ 1/2) (i j : Level 1) :
    Fits (binary f) ⟨corner 1 0 f,corner 1 0 f,corner 1 j (1/2-f),corner i 0 (1/2-f)⟩ := by
  have hn := sub_nonneg.mpr hh
  refine ⟨extreme_nn (atom_nn _ hf) _,extreme_nn (atom_nn _ hf) _,extreme_nn (atom_nn _ hn) _,
    extreme_nn (atom_nn _ hn) _,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [binary,corner_col,atom_sub] <;>
    simp only [corner,extreme_row,atom_sub,atom_total,le_refl]

theorem binary_cut {w : Tab 1} (hw : Nonneg w)
    (hr : Part (atom 1 (1/2)) (row w)) (hc : Part (atom 0 (1/2)) (col w)) :
    total (row w) ≤ loss (gain 1 0) w := by
  have ha := pre_comp hr.le 1
  have hb := post_comp hc.le 1
  have h₁ : pre (atom 1 (1/2)) 1 = 0 := by
    apply sum_eq_zero; intro i _
    by_cases h : i = 1
    · subst i; simp
    · simp [atom,h]
  have h₂ : post (atom 0 (1/2)) 1 = 0 := by
    rw [post,atom_total,pre,sum_eq_single (0 : Level 1)]
    · simp [atom]
    · intro i _ h; simp [h]
    · simp
  rw [h₁] at ha
  rw [h₂,post] at hb
  have h := cut_le hw (1 : Level 1) (gain_valid 1 0)
  rw [show gain 1 0 1 = 1 from rfl,show (1 : Level 1).val = 1 from rfl] at h
  linarith [total_row w]

theorem binary_example {f : ℝ} (hf : 0 ≤ f) (hh : f ≤ 1/2) :
    lower (binary f) (gain 1 0) = 2*f ∧ upper (binary f) (gain 1 0) = 1 := by
  have ho := binary_valid f
  have hd := gain_valid 1 0
  have h₀ := binary_fit hf hh 0 1
  have h₁ := binary_fit hf hh 1 0
  have hl := (h₀.bounds ho hd).1
  have hu := (h₁.bounds ho hd).2
  simp [cost,corner_cost] at hl hu
  obtain ⟨w,h,he⟩ := attain_lower ho ⟨_,h₀⟩ hd
  obtain ⟨v,hv,hv'⟩ := attain_upper ho ⟨_,h₀⟩ hd
  have hc : total (row w.C) ≤ loss (gain 1 0) w.C := by
    refine binary_cut h.c (fun i => ⟨row_nn h.c i,?_⟩) (fun i => ⟨col_nn h.c i,?_⟩)
    · rw [h.cR]; exact sub_le_self _ (row_nn h.nvr i)
    · rw [h.cS]; exact sub_le_self _ (col_nn h.alw i)
  have hg : total (row w.F) ≤ loss (gain 1 0) w.F := by
    refine binary_cut h.f (fun i => ⟨row_nn h.f i,?_⟩) (fun i => ⟨col_nn h.f i,?_⟩)
    · rw [h.fr]; exact sub_le_self _ (row_nn h.nvr i)
    · rw [h.fs]; exact sub_le_self _ (col_nn h.alw i)
  have hm : total (row w.F) = f := le_antisymm h.hi h.lo
  have hn : row w.C = row w.F := h.cR.trans h.fr.symm
  unfold cost at he
  exact ⟨le_antisymm (by linarith) (by
    rw [hn] at hc
    linarith [loss_nn h.nvr (gain 1 0),loss_nn h.alw (gain 1 0)]),
    le_antisymm (by linarith [hv.cost_flip ho hd,hv.flip.cost_nn (rev (gain 1 0))])
      (by linarith)⟩

end IV
