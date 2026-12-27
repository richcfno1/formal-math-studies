import Experiment
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.Interval.Finset.Fin

/-! The ordered simplex and its nested uniform vertices. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def nextVal (m : Fin n → ℝ) (j : Fin n) : ℝ :=
  if h : j.val + 1 < n then m ⟨j.val + 1, h⟩ else 0

def size (j : Fin n) : ℝ := ↑(j.val + 1 : ℕ)

def layer (m : Fin n → ℝ) (j : Fin n) : ℝ := size j * (m j - nextVal m j)

def vertex (j i : Fin n) : ℝ := if i ≤ j then 1 / size j else 0

theorem size_pos (j : Fin n) : 0 < size j := Nat.cast_pos.mpr (Nat.succ_pos _)

theorem layer_nonneg {m : Fin n → ℝ} (hm : Ranked m) (j : Fin n) : 0 ≤ layer m j := by
  apply mul_nonneg (size_pos _).le
  unfold nextVal
  split
  · exact sub_nonneg.mpr (hm.2 (show j ≤ _ from Nat.le_succ j.val))
  · simpa using hm.1.1 j

theorem vertex_ranked (j : Fin n) : Ranked (vertex j) := by
  have h := one_div_pos.mpr (size_pos j)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i k he => ?_⟩
  · unfold vertex; split <;> linarith
  · unfold vertex
    rw [← sum_filter, show univ.filter (fun i => i ≤ j) = Iic j by ext; simp,
      sum_const, nsmul_eq_mul, Fin.card_Iic]
    exact mul_one_div_cancel (size_pos j).ne'
  · unfold vertex
    split_ifs <;> first | linarith | omega

theorem telescope (m : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Ici i, (m j - nextVal m j) = m i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.reverseInduction with
    | last =>
      have he : Ici (Fin.last n) = {Fin.last n} := by
        ext i
        simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]; omega
      simp [he, nextVal]
    | cast i ih =>
      have he : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      rw [he, sum_insert (by simp), ih]
      have he' : nextVal m i.castSucc = m i.succ := by
        unfold nextVal
        rw [dite_eq_left (by simp)]
        rfl
      rw [he', sub_add_cancel]

theorem mixture (m : Fin n → ℝ) (i : Fin n) :
    ∑ j, layer m j * vertex j i = m i := by
  calc
    _ = ∑ j, if i ≤ j then m j - nextVal m j else 0 := by
      refine sum_congr rfl fun j _ => ?_
      unfold vertex layer
      split
      · field_simp [(size_pos j).ne']
      · exact mul_zero _
    _ = _ := by rw [← sum_filter, show univ.filter (fun j => i ≤ j) = Ici i by ext; simp, telescope]

theorem layer_prob {m : Fin n → ℝ} (hm : Ranked m) : Prob (layer m) := by
  refine ⟨layer_nonneg hm, ?_⟩
  have h : ∑ i, ∑ j, layer m j * vertex j i = 1 := by simp_rw [mixture]; exact hm.1.2
  rw [sum_comm] at h
  simpa only [← mul_sum, fun j => (vertex_ranked j).1.2, mul_one] using h

theorem layer_mean (E : Experiment n Y) (i : Fin n) :
    layer (profile E) i = ∑ y, E.w y * layer (E.p y) i := by
  unfold layer nextVal
  split
  · unfold profile col
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  · simp only [sub_zero, profile, col, mul_sum]
    exact sum_congr rfl fun y _ => by ring

def ceiling (F : (Fin n → ℝ) → ℝ) (m : Fin n → ℝ) : ℝ := ∑ j, layer m j * F (vertex j)

theorem jensen {w : Y → ℝ} {p : Y → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
    (hw : Prob w) (hp : ∀ y, Ranked (p y)) (hf : ConvexOn ℝ {m | Ranked m} F) :
    F (fun i => ∑ y, w y * p y i) ≤ ∑ y, w y * F (p y) := by
  have h := hf.map_sum_le (fun y _ => hw.1 y) hw.2 (p := p) (fun y _ => hp y)
  have he : ∑ y, w y • p y = fun i => ∑ y, w y * p y i := by
    funext i
    simp
  simpa only [he, smul_eq_mul] using h

theorem vertex_bound {m : Fin n → ℝ} (hm : Ranked m) {F : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ {p | Ranked p} F) : F m ≤ ceiling F m := by
  have h := jensen (layer_prob hm) vertex_ranked hf
  rw [show (fun i => ∑ j, layer m j * vertex j i) = m from funext (mixture m)] at h
  exact h

theorem convex_bounds (E : Experiment n Y) {F : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ {m | Ranked m} F) :
    F (profile E) ≤ cost E F ∧ cost E F ≤ ceiling F (profile E) := by
  refine ⟨jensen E.mass E.ordered hf, ?_⟩
  calc
    _ ≤ ∑ y, E.w y * ceiling F (E.p y) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (vertex_bound (E.ordered y) hf) (E.mass.1 y)
    _ = _ := by
      simp only [ceiling, layer_mean, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

end
end RankRisk
