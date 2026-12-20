import Interpolation

open Finset
namespace Clusteron
noncomputable section

def pointRatio (y : ℤ) (d j : ℕ) : K :=
  scalar ((d:ℚ)-j) * (lin (y+d))⁻¹

def piece (n : ℕ) (y : ℤ) (j d : ℕ) : K :=
  pointRatio y d j ^ (n-1) * (lin (y+j))⁻¹

theorem node_div {n j : ℕ} (hj : j ∈ range n) (y : ℤ) :
    embed (nodePoly n y j) * potential (w y) n flat = (lin (y+j))⁻¹ := by
  apply mul_right_cancel₀ (lin_ne (y+j))
  rw [mul_right_comm,inv_mul_cancel₀ (lin_ne _)]
  change embed _ * embed _ * _ = _
  rw [← map_mul,nodePoly,prod_erase_mul _ (fun i : ℕ => factor (y+i)) hj,map_prod]
  rw [potential,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  exact mul_inv_cancel₀ (lin_ne _)

theorem partial_fractions {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    potential (w y) n flat =
      ∑ j ∈ range n, scalar (weight n j) * piece n y j (n-1) := by
  let l := lin (y+↑(n-1))
  have hl : l ≠ 0 := lin_ne _
  calc
    _ = embed (factor (y+↑(n-1)) ^ (n-1)) * potential (w y) n flat * (l⁻¹)^(n-1) := by
      rw [map_pow,inv_pow]
      change _ = l^(n-1) * _ * _
      rw [mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ hl),one_mul]
    _ = _ := by
      rw [interpolation hn,interp,map_sum,sum_mul,sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,embed_C,map_mul,map_pow,mul_assoc _ (embed _) _,node_div hj,
        piece,pointRatio,mul_pow]
      unfold l
      ring

theorem ratio_repr (y : ℤ) (d j : ℕ) :
    pointRatio y d j = 1 - lin (y+j) * (lin (y+d))⁻¹ := by
  have H : scalar ((d:ℚ)-j) = lin (y+d)-lin (y+j) := by
    rw [lin_sub,map_sub,map_natCast,map_natCast]
    push_cast
    ring
  rw [pointRatio,H,sub_mul,mul_inv_cancel₀ (lin_ne _)]

theorem ratio_diff (y : ℤ) (d j : ℕ) :
    (pointRatio y (d+1) j - pointRatio y d j) * (lin (y+j))⁻¹ =
      (lin (y+↑(d+1)))⁻¹ * (lin (y+d))⁻¹ := by
  have hd := (resolvent y).diff d (d+1)
  unfold w at hd
  push_cast at hd
  rw [show (d:K)+1-d = 1 by ring,one_mul] at hd
  rw [ratio_repr,ratio_repr,Nat.cast_add,Nat.cast_one]
  calc
    _ = ((lin (y+d))⁻¹ - (lin (y+(d+1)))⁻¹) * (lin (y+j) * (lin (y+j))⁻¹) := by ring
    _ = _ := by rw [hd,mul_inv_cancel₀ (lin_ne _),mul_one,mul_comm]

end
end Clusteron
