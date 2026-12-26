import Cap

/-!
# A path of five-vertex realizations

Keep the degree of atom zero fixed. The least adjacent product varies
continuously from the lower envelope to the complete-join cap.
-/

namespace OddCut

open Finset
noncomputable section

def span (d : ℝ) : ℝ := 1-5*d/2

def segment (d u : ℝ) : I → ℝ :=
  ![low d + 4*u/3, low d + u, high d - 2*u/3, high d - 2*u/3, high d - u]

def value (d u : ℝ) : ℝ := (low d + 4*u/3)*(low d+u)

variable {d u r : ℝ}

theorem segment_range (hd : 5*d ≤ 2) (hl : low d^2 ≤ r) (hr : r ≤ cap d) :
    ∃ u, 0 ≤ u ∧ u ≤ span d ∧ value d u = r := by
  have hp : 0 ≤ span d := by unfold span;linarith
  have h0 : value d 0 = low d^2 := by unfold value;ring
  have h1 : value d (span d) = cap d := by unfold value span cap low;ring
  have hc : Continuous (value d) := by
    unfold value
    fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hp hc.continuousOn
    (show r ∈ Set.Icc (value d 0) (value d (span d)) by rw [h0,h1];exact ⟨hl,hr⟩)
  exact ⟨u,hu.1,hu.2,he⟩

theorem segment_data (hd : 0 < low d) (h0 : 0 ≤ u) (h1 : u ≤ span d) :
    Prob (segment d u) ∧
    (∀ i, d ≤ segment d u (nx i) + segment d u (pv i)) ∧
    segment d u (nx 0) + segment d u (pv 0) = d := by
  unfold low span at *
  refine ⟨⟨fun i => ?_,?_⟩,fun i => ?_,?_⟩
  · fin_cases i <;> norm_num [segment,low,high] <;> linarith
  · rw [five_sum]
    norm_num [segment,low,high]
    ring
  · fin_cases i <;> norm_num [segment,low,high,nx,pv] <;> linarith
  · norm_num [segment,low,high,nx,pv]
    ring

theorem segment_least (hd : 0 < low d) (h0 : 0 ≤ u) (h1 : u ≤ span d) (i : I) :
    value d u ≤ segment d u i * segment d u (nx i) := by
  have hab : low d + u ≤ low d + 4*u/3 := by linarith
  have hac : low d + 4*u/3 ≤ high d - 2*u/3 := by unfold low high span at *;linarith
  have hbe : low d + u ≤ high d - u := by unfold low high span at *;linarith
  have ha : 0 ≤ low d + 4*u/3 := by linarith
  have hb : 0 ≤ low d + u := by linarith
  have hc := ha.trans hac
  unfold value
  fin_cases i
  · exact le_rfl
  · exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hac hb)
  · exact mul_le_mul hac (hab.trans hac) hb hc
  · exact mul_le_mul hac hbe hb hc
  · exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hbe ha)

theorem segment_fixed (hd : 0 < low d) (h0 : 0 ≤ u) (h1 : u ≤ span d) :
    Fixed (segment d u) (full id) d (value d u) := by
  obtain ⟨hw, hm, hx⟩ := segment_data hd h0 h1
  have ha := full_model hw Function.surjective_id (d := d) (by rw [atom_sizes]; exact hm)
  have hp : 0 < value d u := mul_pos (by linarith) (by linarith)
  have hl := (full_criterion ha hd hp.le).mpr (by rw [atom_sizes];exact segment_least hd h0 h1)
  have hu := join_cap ha 0
  rw [atom_sizes] at hu
  refine ⟨dense_of_model ha (hp.trans_le hl), le_antisymm hu hl, 0, ?_⟩
  rw [full_row,atom_sizes]
  exact hx

theorem five_realize (ht : 3 < 8*d) (hd : 5*d ≤ 2) (hl : low d^2 ≤ r) (hr : r ≤ cap d) :
    ∃ w : I → ℝ, Fixed w (full id) d r := by
  obtain ⟨u,h0,h1,rfl⟩ := segment_range hd hl hr
  exact ⟨_,segment_fixed (by unfold low;linarith) h0 h1⟩

end
end OddCut
