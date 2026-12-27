import Complete

/-!
# Binary realization with a prescribed minimum degree

Class two splits into a neighbor and a nonneighbor of the
last vertex. The six-vertex core already forces the desired distance.
The last vertex tunes the minimum degree without disturbing the witness cut.
-/

namespace OddCut

open Finset
noncomputable section

def group7 : Fin 7 → I := ![0,1,2,3,4,2,3]
def first6 (x : Fin 7) : Prop := x ≠ 6

def edge7 (x y : Fin 7) : ℝ :=
  if (x = 6 ∧ y = 5) ∨ (y = 6 ∧ x = 5)
    then 0 else full group7 x y

def weights7 (d q z e : ℝ) : Fin 7 → ℝ :=
  ![q,q,d-z,z-e,z,2*z-d,e]

theorem edge7_binary : Binary edge7 := by
  intro x y
  unfold edge7
  split
  · exact Or.inl rfl
  · exact full_binary _ _ _

theorem edge7_kernel : Kernel edge7 := by
  constructor
  · intro x y
    unfold edge7
    exact if_congr or_comm rfl (full_symm _ _ _)
  · intro x y
    rcases edge7_binary x y with h | h <;> simp [h]
  · intro x y
    rcases edge7_binary x y with h | h <;> simp [h]

theorem edge7_core : Core edge7 group7 first6 := by
  intro x y hx hy hn
  unfold first6 at hx hy
  simp [edge7, hx, hy, full, bit_true hn]

theorem edge7_shape (x y : Fin 7) (hp : 0 < edge7 x y) :
    Near (group7 x) (group7 y) := by
  by_contra hn
  simp [edge7, full, bit_false hn] at hp

theorem edge7_onto : Function.Surjective group7 := by
  intro i
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

variable {d q z e : ℝ}

theorem weights7_prob (hd : 1/3 < d) (hq : 0 < q) (hz : d < 2*z)
    (he : 0 < e) (hc : q ≤ z-e) (ht : 2*q+3*z = 1) :
    Prob (weights7 d q z e) := by
  constructor
  · intro x
    fin_cases x <;> norm_num [weights7] <;> linarith
  · rw [Fin.sum_univ_seven]
    norm_num [weights7]
    linarith

theorem weights7_core (d : ℝ) (he : 0 < e) (hc : q ≤ z-e) (i : I) :
    q ≤ mass (weights7 d q z e) (part group7 first6 i) := by
  classical
  unfold mass avg
  rw [Fin.sum_univ_seven]
  fin_cases i <;> norm_num [weights7, part, group7, first6, bit] <;> linarith

theorem weights7_small (d q z e : ℝ) :
    size (weights7 d q z e) group7 0 = q ∧ size (weights7 d q z e) group7 (nx 0) = q := by
  unfold size mass avg
  constructor <;> rw [Fin.sum_univ_seven] <;> norm_num [weights7, cell, group7, bit,nx]

theorem weights7_degrees (hd : d ≤ q+z-e) (hz : d < 2*z) (he : 0 < e) :
    (∀ x, d ≤ avg (weights7 d q z e) (edge7 x)) ∧
      avg (weights7 d q z e) (edge7 6) = d := by
  constructor
  · intro x
    rw [avg, Fin.sum_univ_seven]
    fin_cases x <;> norm_num [weights7, edge7, group7, full, bit, Near, nx, pv] <;> linarith
  · rw [avg, Fin.sum_univ_seven]
    norm_num [weights7, edge7, group7, full, bit, Near, nx, pv]

theorem interior_data (hd : 1/3 < d) (hl : low d < q) (hq : 0 < q) (hu : 5*q < 1) :
    ∃ z e, Prob (weights7 d q z e) ∧ (∀ x, d ≤ avg (weights7 d q z e) (edge7 x)) ∧
      avg (weights7 d q z e) (edge7 6) = d ∧
      ∀ i, q ≤ mass (weights7 d q z e) (part group7 first6 i) := by
  let z := (1-2*q)/3
  let e := min (z-q) (q+z-d)
  unfold low at hl
  have hz : d < 2*z := by unfold z; linarith
  have he : 0 < e := by unfold e z; exact lt_min (by linarith) (by linarith)
  have hc : q ≤ z-e := by linarith [show e ≤ z-q from min_le_left _ _]
  have hd' : d ≤ q+z-e := by linarith [show e ≤ q+z-d from min_le_right _ _]
  obtain ⟨h1,h2⟩ := weights7_degrees hd' hz he
  exact ⟨z,e,weights7_prob hd hq hz he hc (by unfold z;ring),h1,h2,weights7_core d he hc⟩

theorem interior_example (hd : 1/3 < d) (hl : low d < q) (hq : 0 < q) (hu : 5*q < 1) :
    ∃ w : Fin 7 → ℝ, Dense w edge7 d ∧ distance w edge7 = q^2 ∧ avg w (edge7 6) = d := by
  obtain ⟨z,e,hw,hdeg,h7,hm⟩ := interior_data hd hl hq hu
  have h : RingModel (weights7 d q z e) edge7 group7 d :=
    ⟨hw,edge7_kernel,hdeg,edge7_onto,edge7_shape⟩
  have hlow := core_bound h edge7_core hq.le hm
  refine ⟨_, dense_of_model h ((sq_pos_of_pos hq).trans_le hlow), ?_, h7⟩
  have hcap := hole_pos h 0
  obtain ⟨h1,h2⟩ := weights7_small d q z e
  rw [hole,h1,h2] at hcap
  exact le_antisymm ((distance_le _ _ _).trans ((seam_loss h 0).trans_le (by linarith))) hlow

end
end OddCut
