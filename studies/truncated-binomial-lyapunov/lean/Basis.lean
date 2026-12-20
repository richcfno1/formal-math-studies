import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def w (n i : ℕ) : ℝ := n.choose i
def total (n m : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (m+1), w n i * f i
def Z (n m : ℕ) := ∑ i ∈ range (m+1), w n i
def prob (n m i : ℕ) := w n i / Z n m
def mean (n m : ℕ) := ∑ i ∈ range (m+1), prob n m i * i
def moment (n m p : ℕ) := ∑ i ∈ range (m+1), prob n m i * |(i:ℝ)-mean n m|^p
def V (n m : ℕ) := moment n m 2
def Q (n m : ℕ) := moment n m 4

theorem wn (n i : ℕ) : 0≤w n i := by unfold w;positivity

theorem zp (n m : ℕ) : 0<Z n m := by
  apply sum_pos' (fun i _ => wn n i)
  exact ⟨0,mem_range.mpr (by omega),by simp [w]⟩

theorem dist (n m : ℕ) : (∀ i, 0≤prob n m i) ∧ (∑ i ∈ range (m+1),prob n m i)=1 :=
  ⟨fun i => div_nonneg (wn n i) (zp n m).le,by
    simp only [prob,div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv]
    exact div_self (zp n m).ne'⟩

theorem mn (n m p : ℕ) : 0≤moment n m p :=
  sum_nonneg (fun i _ => mul_nonneg ((dist n m).1 i) (by positivity))

theorem mq (n m p : ℕ) :
    moment n m p * Z n m = total n m (fun i => |(i:ℝ)-mean n m|^p) := by
  rw [moment,total,sum_mul]
  apply sum_congr rfl
  intro i _
  unfold prob
  have := zp n m
  field_simp

theorem tv (n m : ℕ) :
    V n m * Z n m = total n m (fun i => ((i:ℝ)-mean n m)^2) := by
  simp only [V,mq,sq_abs]

theorem tq (n m : ℕ) :
    Q n m * Z n m = total n m (fun i => ((i:ℝ)-mean n m)^4) := by
  simp only [Q,mq,Even.pow_abs (show Even 4 by decide)]

theorem total_add (n m : ℕ) (f g : ℕ → ℝ) :
    total n m (fun i => f i + g i) = total n m f + total n m g := by
  simp [total,mul_add,sum_add_distrib]

theorem total_sub (n m : ℕ) (f g : ℕ → ℝ) :
    total n m (fun i => f i - g i) = total n m f - total n m g := by
  simp [total,mul_sub,sum_sub_distrib]

theorem scale (n m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    total n m (fun i => c * f i) = c * total n m f := by
  simp only [total,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem constant (n m : ℕ) (c : ℝ) : total n m (fun _ => c) = Z n m * c := by
  rw [total,Z,sum_mul]

theorem mono {f g : ℕ → ℝ} (h : ∀ i, i≤m → f i≤g i) : total n m f ≤ total n m g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (wn _ _)

theorem center (n m : ℕ) : total n m (fun i => (i:ℝ)-mean n m) = 0 := by
  rw [total_sub,constant,sub_eq_zero,mean,mul_sum,total]
  apply sum_congr rfl
  intro i _
  unfold prob
  have := zp n m
  field_simp

end
end Bins
