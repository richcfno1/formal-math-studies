import ExactLaw

open Finset
namespace Clusteron
noncomputable section

def inRun (n : ℕ) (h : State) (g : ℤ) := {k ∈ choices n h | key h k = g}

theorem valid_resolution {n : ℕ} {h : State} (v : Valid n h) (y : ℤ) :
    (∑ d ∈ Ico 1 n, column n (law n h) y d) = potential (w y) n h := by
  rw [mixture scalar (resolvent y) v,mix,sum_comm]
  simp only [column,kernel,w,atom,← add_sub_assoc]

theorem fixed_run {n : ℕ} {h : State} (v : Valid n h) (g y : ℤ) :
    (∑ k ∈ inRun n h g, potential (w y) n (move h k)) =
      ∑ _k ∈ inRun n h g, potential (w y) n h := by
  by_cases he : (block n h g).Nonempty
  · obtain ⟨a,b,hab,hb,H⟩ := block_bounds v he
    rw [inRun,cut_block hb H]
    exact run_mean (resolvent y) hab hb H
  have hx : inRun n h g = ∅ := by
    by_contra hn
    obtain ⟨k,hk⟩ := ne_empty_iff_nonempty.mp hn
    obtain ⟨hc,he'⟩ := mem_filter.mp hk
    exact he ⟨k,mem_filter.mpr ⟨(mem_filter.mp hc).1,he'⟩⟩
  rw [hx,sum_empty,sum_empty]

theorem column_sum (n : ℕ) (y : ℤ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ d ∈ Ico 1 n, column n (fun d r => ∑ k ∈ s, f k d r) y d) =
      ∑ k ∈ s, ∑ d ∈ Ico 1 n, column n (f k) y d := by
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun d _ => ?_
  simp only [column,map_sum,sum_mul]
  rw [sum_comm]

/-- The entire law obeys the mean equation for every run separately. -/
theorem run_law {n d r : ℕ} (hn : 2 ≤ n) {h : State} (v : Valid n h) (g : ℤ)
    (hd : d ∈ Ico 1 n) (hr : r ∈ Ico 1 n) :
    (∑ k ∈ inRun n h g, law n (move h k) d r) =
      ∑ _k ∈ inRun n h g, law n h d r := by
  let s := inRun n h g
  let f (d r : ℕ) := ∑ k ∈ s, law n (move h k) d r
  let l (d r : ℕ) := ∑ _k ∈ s, law n h d r
  have H (y : ℤ) :
      (∑ j ∈ Ico 1 n, column n (fun j r => f j r - l j r) y j) = 0 := by
    have h1 := column_sum n y s (fun k => law n (move h k))
    have h2 := column_sum n y s (fun _ => law n h)
    have he : (∑ j ∈ Ico 1 n, column n f y j) = ∑ j ∈ Ico 1 n, column n l y j := by
      refine h1.trans (Eq.trans ?_ h2.symm)
      simp_rw [valid_resolution v]
      rw [← fixed_run v g y]
      exact sum_congr rfl fun k hk =>
        valid_resolution (valid_move v (mem_filter.mp hk).1) y
    simp only [column,map_sub,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (joint_independent hn _ H d hd r hr)

end
end Clusteron
