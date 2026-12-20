import Gamma
open Finset
namespace EulerGamma
noncomputable section

def cell (r u v : ℝ) (n k j : ℕ) :=
  G r n k j * (u*v)^j * (u+v)^(n-(k+2*j))

def S (r u v : ℝ) (n k : ℕ) :=
  ∑ j ∈ range (n+1), cell r u v n k j

def high (r u v : ℝ) (n k j : ℕ) :=
  if j=0 then 0 else ((k:ℝ)+1+r)*u*v * cell r u v n (k+1) (j-1)

theorem cellStep (r u v : ℝ) (n k j : ℕ) :
    cell r u v (n+1) k j =
    k * cell r u v n (k-1) j + ((k:ℝ)+1)*(u+v) * cell r u v n k j +
    high r u v n k j := by
  unfold high cell
  rw [G,add_mul,add_mul,add_mul,add_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases hk : k=0
    · simp [hk]
    rw [show n+1-(k+2*j) = n-(k-1+2*j) by omega]
    ring
  · by_cases h : n < k+2*j
    · rw [outside r _ _ _ h]
      ring
    rw [show n+1-(k+2*j) = (n-(k+2*j))+1 by omega,pow_succ]
    ring
  · split
    · ring
    · rw [show n+1-(k+2*j) = n-(k+1+2*(j-1)) by omega,
        show (u*v)^j = (u*v)^(j-1) * (u*v) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring

theorem pad (r u v : ℝ) (n k : ℕ) :
    (∑ j ∈ range (n+2), cell r u v n k j) = S r u v n k := by
  rw [sum_range_succ, S]
  simp [cell,outside r n k (n+1) (by omega)]

theorem highSum (r u v : ℝ) (n k : ℕ) :
    (∑ j ∈ range (n+2), high r u v n k j) =
      ((k:ℝ)+1+r)*u*v * S r u v n (k+1) := by
  rw [sum_range_succ',S,mul_sum]
  simp [high]

theorem gammaExpansion (r u v : ℝ) (n k : ℕ) : M r u v n k = S r u v n k := by
  induction n generalizing k with
  | zero => simp [M,S,cell,G]
  | succ n ih =>
    rw [M,ih,ih k,ih (k+1)]
    symm
    rw [S]
    simp only [cellStep r u v n k,sum_add_distrib,← mul_sum,pad,highSum]

end
end EulerGamma
