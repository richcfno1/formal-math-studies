import Circuit

/-!
The open-circuit Green matrix and its normalization. Currents on an arbitrary
loaded experiment supply positive factors in an exact two-network identity.
-/

namespace Shunt
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (A B : Net V) {g : V → ℝ}

def pulse (i j : V) : ℝ := if j = i then 1 else 0

def green (i : V) := solve A 0 (pulse i)

def base := voltage A 0

def kernel (i j : V) : ℝ :=
  (green A i j + pulse i j) / (base A i * base A j)

def flow (g : V → ℝ) (i : V) := base A i * (g i * voltage A g i)

omit [DecidableEq V] in
theorem base_pos (i : V) : 0 < base A i := (volt_bounds A (g := 0) (fun _ => le_rfl) i).1

omit [DecidableEq V] in
theorem flow_pos (hg : ∀ i, 0 ≤ g i) {i : V} (hi : 0 < g i) : 0 < flow A g i :=
  mul_pos (base_pos A i) (mul_pos hi (volt_bounds A hg i).1)

omit [DecidableEq V] in
theorem flow_sum (hg : ∀ i, 0 ≤ g i) :
    ∑ i, flow A g i = response A g - response A 0 := by
  rw [response_diff A (h := 0) hg (fun _ => le_rfl)]
  exact sum_congr rfl fun i _ => by simp [flow, base, mul_comm]

theorem green_eq (i : V) : nodal A 0 (green A i) = pulse i :=
  solve_spec A (fun _ => le_rfl) _

theorem green_action (i : V) (x : V → ℝ) :
    (∑ j, green A i j * nodal A 0 x j) = x i := by
  rw [reciprocity, green_eq]
  simp [pulse]

theorem green_symm (i j : V) : green A i j = green A j i := by
  have h := green_action A i (green A j)
  rw [green_eq] at h
  simpa [pulse] using h

theorem kernel_symm (i j : V) : kernel A i j = kernel A j i := by
  unfold kernel
  rw [green_symm A, mul_comm]
  simp [pulse, eq_comm]

theorem green_voltage (hg : ∀ j, 0 ≤ g j) (i : V) :
    (∑ j, green A i j * (g j * voltage A g j)) = base A i - voltage A g i := by
  have h := green_action A i (base A - voltage A g)
  rw [← Pi.sub_apply, ← h]
  apply sum_congr rfl
  intro j _
  rw [map_sub, Pi.sub_apply]
  have hb : nodal A 0 (base A) = A.feed := volt_eq A (fun _ => le_rfl)
  rw [hb]
  congr 1
  have he := congrFun (volt_eq A hg) j
  rw [nodal_apply] at he ⊢
  simp only [Pi.zero_apply]
  linarith

/-- An equation valid at every tap, including unused ones. -/
theorem kernel_flow (hg : ∀ j, 0 ≤ g j) (i : V) :
    (∑ j, kernel A i j * flow A g j) = 1 - (1-g i) * voltage A g i / base A i := by
  have hb := (base_pos A i).ne'
  have he (j : V) : kernel A i j * flow A g j =
      ((green A i j + pulse i j) * (g j * voltage A g j)) / base A i := by
    have hj := (base_pos A j).ne'
    unfold kernel flow
    field_simp
  simp_rw [he, div_eq_mul_inv, ← sum_mul]
  simp only [add_mul, sum_add_distrib, green_voltage A hg]
  simp [pulse]
  field_simp
  ring

/-- Contribution of the difference of normalized Green matrices. -/
def contrast (g : V → ℝ) :=
  ∑ i, ∑ j, (kernel B i j - kernel A i j) * flow A g i * flow B g j

/-- The scalar that orders two baseline potentials. -/
def ratioGap (i : V) := base A i / base B i - base B i / base A i

def shift (g : V → ℝ) (i : V) :=
  (g i * (1 - g i)) * (voltage A g i * voltage B g i) * ratioGap A B i

theorem contrast_eq (hg : ∀ j, 0 ≤ g j) :
    contrast A B g = (response A g - response A 0) - (response B g - response B 0) -
      ∑ i, shift A B g i := by
  let L := fun (C E : Net V) =>
    ∑ i, flow C g i * (1 - (1 - g i) * voltage E g i / base E i)
  have hl (C E : Net V) :
      (∑ i, ∑ j, kernel E i j * flow C g i * flow E g j) = L C E := by
    apply sum_congr rfl
    intro i _
    rw [← kernel_flow E hg, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hr : (∑ i, ∑ j, kernel A i j * flow A g i * flow B g j) = L B A := by
    rw [← hl, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [kernel_symm A]; ring
  unfold contrast
  simp only [sub_mul, sum_sub_distrib]
  rw [hr, hl, ← flow_sum A hg, ← flow_sum B hg]
  unfold L
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have ha := (base_pos A i).ne'
  have hb := (base_pos B i).ne'
  unfold flow shift ratioGap
  field_simp
  ring

end
end Shunt
