import Riccati

open PowerSeries
namespace EulerGamma
noncomputable section

def P (r u v : ℝ) := E (r*(v-u)) * invPow (D v u) (r+1)
def B (r u v : ℝ) := E (u-r*v) * invPow (D u v) (r+1)
def J (r u v : ℝ) (k : ℕ) := B r u v * R u v ^ k

theorem translate (r u v : ℝ) : P r v u * E ((1-r)*u) = B r u v := by
  unfold P B
  rw [mul_right_comm,addE,show r*(u-v)+(1-r)*u = u-r*v by ring]

theorem homogeneousTransform (r u v : ℝ) (n : ℕ) :
    mulE ((1-r)*u) (row (P r v u)) n = row (B r u v) n := by
  rw [← binomial,translate]

theorem diffB (r u v : ℝ) : derivative (B r u v) =
    C (u+v) * B r u v + C ((r+1)*u*v) * B r u v * R u v := by
  unfold B
  rw [prod,diffE,diffPower,logD]
  simp only [map_mul,map_add,map_neg,map_sub,map_one]
  ring

@[simp] theorem constB (r u v : ℝ) : constantCoeff (B r u v) = 1 := by
  simp [B]

theorem constJ (r u v : ℝ) (k : ℕ) :
    constantCoeff (J r u v k) = if k=0 then 1 else 0 := by
  cases k <;> simp [J]

theorem diffJ (r u v : ℝ) (k : ℕ) : derivative (J r u v k) =
    C (k:ℝ) * J r u v (k-1) +
    C (((k:ℝ)+1)*(u+v)) * J r u v k +
    C (((k:ℝ)+1+r)*u*v) * J r u v (k+1) := by
  cases k with
  | zero =>
    simp only [J,Nat.cast_zero,map_zero,pow_zero,zero_mul,zero_add,mul_one,
      pow_one,one_mul,diffB,add_comm 1 r]
    ring
  | succ k =>
    unfold J
    rw [prod,diffB,derivative_pow,riccati]
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ,map_mul,map_add,map_natCast,map_one]
    ring

def M (r u v : ℝ) : ℕ → ℕ → ℝ
  | 0,k => if k=0 then 1 else 0
  | n+1,k => k*M r u v n (k-1) + ((k:ℝ)+1)*(u+v)*M r u v n k +
      ((k:ℝ)+1+r)*u*v*M r u v n (k+1)

theorem rows (r u v : ℝ) (n k : ℕ) : row (J r u v k) n = M r u v n k := by
  induction n generalizing k with
  | zero => rw [zeroRow,constJ,M]
  | succ n ih =>
    rw [stepRow,diffJ]
    simp only [addRow,scaleRow,ih,M]

theorem moments (r u v : ℝ) (n : ℕ) : row (B r u v) n = M r u v n 0 := by
  simpa [J] using rows r u v n 0

theorem symmetry (r u v : ℝ) (n k : ℕ) : M r u v n k = M r v u n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [M,M,ih,ih k,ih (k+1)]
    ring

end
end EulerGamma
