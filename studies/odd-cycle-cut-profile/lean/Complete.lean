import Core

/-! Complete templates and realization of the lower endpoint. -/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

def Binary (A : V → V → ℝ) : Prop := ∀ x y, A x y = 0 ∨ A x y = 1

theorem positive_distance (hw : Prob w) (hk : Kernel A)
    (hd : 0 < distance w A) : ¬ Bip (supp A) := by
  rintro ⟨b,hb⟩
  have hzero (x y : V) : mono A b x y = 0 := by
    unfold mono
    split
    · rename_i he
      exact le_antisymm (le_of_not_gt fun e => hb _ _ e he) (hk.nonneg x y)
    · rfl
  have hl := distance_le w A b
  unfold loss at hl
  change avg w (fun x => avg w (fun y => mono A b x y)) / 2 ≥ distance w A at hl
  simp only [hzero, avg_const hw, zero_div] at hl
  exact hd.not_ge hl

theorem dense_of_model (h : RingModel w A a d) (hd : 0 < distance w A) :
    Dense w A d := by
  refine ⟨h.prob,h.kernel,⟨?_,?_⟩,positive_distance h.prob h.kernel hd,h.degree⟩
  · intro x y hxy
    unfold supp at *
    rwa [h.kernel.symm]
  · intro x y z hxy hyz hxz
    exact no_common _ _ _ (h.shape _ _ hxy) (h.shape _ _ hyz) (h.shape _ _ hxz)

omit [Fintype V] in
theorem full_binary (a : V → I) : Binary (full a) := by
  intro x y
  unfold full bit
  split <;> simp

omit [Fintype V] in
theorem full_kernel (a : V → I) : Kernel (full a) :=
  ⟨full_symm a,fun _ _ => bit_nonneg _,fun _ _ => bit_le _⟩

theorem full_model (hw : Prob w) (ha : Function.Surjective a)
    (hm : ∀ i, d ≤ size w a (nx i) + size w a (pv i)) :
    RingModel w (full a) a d := by
  refine ⟨hw,full_kernel a,fun x => ?_,ha,fun x y he => ?_⟩
  · rw [full_row]
    exact hm _
  · by_contra hn
    rw [full,bit_false hn] at he
    exact lt_irrefl _ he

theorem atom_sizes (m : I → ℝ) : size m id = m := by
  funext i
  simp [size, mass, avg, cell, bit_dec]

theorem bottom_data (hd : 0 < low d) (hu : 5*d ≤ 2) :
    Prob (bottom d 0) ∧ ∀ i, d ≤ bottom d 0 (nx i) + bottom d 0 (pv i) := by
  have hh : 0 < high d := by unfold high; linarith
  refine ⟨⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · unfold bottom
    split <;> assumption
  · rw [five_sum]
    norm_num [bottom,nx,low,high]
    ring
  · fin_cases i <;> norm_num [bottom,nx,pv,low,high] <;> linarith

/-- Five atoms suffice at the lower endpoint, and the degree bound
is attained at the first atom. -/
theorem bottom_example (hd : 0 < low d) (hu : 5*d ≤ 2) :
    Dense (bottom d 0) (full id) d ∧ distance (bottom d 0) (full id) = low d^2 ∧
    avg (bottom d 0) (full id 0) = d := by
  obtain ⟨hw,hm⟩ := bottom_data hd hu
  have h := full_model hw Function.surjective_id
    (d := d) (by rw [atom_sizes]; exact hm)
  have he := (distance_min h hd).mpr ⟨rfl, 0, atom_sizes _⟩
  refine ⟨dense_of_model h (he.symm ▸ sq_pos_of_pos hd), he, ?_⟩
  rw [full_row, atom_sizes]
  norm_num [bottom,nx,pv,low,high]
  ring

end
end OddCut
