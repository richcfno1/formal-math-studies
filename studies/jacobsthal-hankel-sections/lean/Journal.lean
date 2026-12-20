import Series
import Gap
open PowerSeries
noncomputable section
namespace Jacob

def H (u : ℕ → ℕ → ℚ) (n : ℕ) := (Hankel (fun j => u (j+3) j) n).det

def conjecture := ∀ n, H M n = coeff n claimed

theorem uniqueSeries : ∃! u, series u * divisor = 1 := by
  refine ⟨M,actualSeries,?_⟩
  intro u h
  have he := (equivalence u).mp h
  funext i j
  rw [←pad_nonneg u,←pad_nonneg M]
  exact unique _ _ (fun _ _ => pad_neg u) (fun _ _ => pad_neg M)
    (fun a b => (he a b).trans (represents a b).symm) i j

theorem allOrders (u : ℕ → ℕ → ℚ) (hu : series u * divisor = 1) (n : ℕ) :
    H u n = answer n := by
  have e := funext (offset u ((equivalence _).mp hu))
  rw [H,e,hankelClosed]

theorem threeSections (u : ℕ → ℕ → ℚ) (hu : series u * divisor = 1) :
    mk (H u) = f1 + X*f2 + X^2*f3 := by
  rw [splitIdentity]
  ext n
  rw [coeff_mk,allOrders _ hu,extract]

theorem corrected (n : ℕ) : H M n = coeff n quotient := by
  rw [allOrders _ actualSeries,extract]

theorem test11 : H M 11 = 81 ∧ coeff 11 claimed = 83 := by
  refine ⟨?_,eleven⟩
  rw [allOrders _ actualSeries]
  norm_num [answer,closed]

theorem refutation : ¬conjecture := by
  intro e
  have h := e 11
  rw [test11.1,test11.2] at h
  norm_num at h

theorem errors (n : ℕ) : H M n ≠ coeff n claimed ↔ n%3=2 ∧ 11≤n := by
  rw [allOrders _ actualSeries,gapFormula,ne_eq,eq_comm,add_eq_left]
  exact whenGap n

end Jacob
