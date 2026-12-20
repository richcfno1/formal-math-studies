import RationalFormula

open Finset
namespace Clusteron
noncomputable section

def powers (n d j r : ℕ) :=
  ((d:ℚ)-j)^(r-1) * ((d:ℚ)-1-j)^(n-1-r)

def jointFormula (n d r : ℕ) : ℚ :=
  ∑ j ∈ range d, weight n j * powers n d j r

theorem ratio_term (y : ℤ) (d j : ℕ) {n r : ℕ} (hr : r ∈ Ico 1 n) :
    scalar (powers n (d+1) j r) * atom n (y+↑(d+1)) r =
      (pointRatio y (d+1) j ^ (r+1-1) * pointRatio y d j ^ (n-(r+1)) -
       pointRatio y (d+1) j ^ (r-1) * pointRatio y d j ^ (n-r)) * (lin (y+j))⁻¹ := by
  rw [mem_Ico] at hr
  let a := pointRatio y (d+1) j
  let b := pointRatio y d j
  have h : a^(r+1-1)*b^(n-(r+1))-a^(r-1)*b^(n-r) =
      (a^(r-1)*b^(n-1-r))*(a-b) := by
    rw [Nat.add_sub_cancel,show n-(r+1) = n-1-r by omega,
      show a^r = a^(r-1)*a by rw [← pow_succ,Nat.sub_add_cancel hr.1],
      show b^(n-r) = b^(n-1-r)*b by rw [← pow_succ];congr 1;omega]
    ring
  unfold a b at h
  rw [h,mul_assoc _ _ ((lin (y+j))⁻¹),ratio_diff]
  rw [pointRatio,pointRatio,powers,atom,map_mul,map_pow,map_pow,mul_pow,mul_pow,
    show y+↑(d+1)-1 = y+d by omega,
    show ((d+1:ℕ):ℚ)-1 = d by push_cast;ring]
  have h1 : ((lin (y+↑(d+1)))⁻¹)^r =
      ((lin (y+↑(d+1)))⁻¹)^(r-1) * (lin (y+↑(d+1)))⁻¹ := by
    rw [← pow_succ,Nat.sub_add_cancel hr.1]
  have h2 : ((lin (y+d))⁻¹)^(n-r) =
      ((lin (y+d))⁻¹)^(n-1-r) * (lin (y+d))⁻¹ := by
    rw [← pow_succ];congr 1;omega
  rw [h1,h2]
  ring

theorem piece_step {n : ℕ} (hn : 2 ≤ n) (y : ℤ) (j d : ℕ) :
    (∑ r ∈ Ico 1 n, scalar (powers n (d+1) j r) * atom n (y+↑(d+1)) r) =
      piece n y j (d+1) - piece n y j d := by
  let g (r : ℕ) := pointRatio y (d+1) j ^ (r-1) * pointRatio y d j ^ (n-r)
  calc
    _ = ∑ r ∈ Ico 1 n, (g (r+1) - g r) * (lin (y+j))⁻¹ :=
      sum_congr rfl fun r hr => ratio_term y d j hr
    _ = _ := by
      rw [← sum_mul,sum_Ico_sub g (by omega)]
      simp [g,piece,sub_mul]

theorem piece_self {n : ℕ} (hn : 2 ≤ n) (y : ℤ) (j : ℕ) : piece n y j j = 0 := by
  simp [piece,pointRatio,zero_pow (show n-1 ≠ 0 by omega)]

theorem formula_column {n : ℕ} (hn : 2 ≤ n) (y : ℤ) (d : ℕ) :
    column n (jointFormula n) y (d+1) =
      ∑ j ∈ range (d+1), scalar (weight n j) *
        (piece n y j (d+1) - piece n y j d) := by
  unfold column jointFormula
  simp_rw [map_sum,map_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,piece_step hn]

end
end Clusteron
