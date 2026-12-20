import Forms
import Mathlib.Algebra.Polynomial.Roots

open Finset
namespace EulerGamma
noncomputable section

def polynomial (n : ℕ) (c : Vector) : Polynomial ℝ :=
  ∑ i ∈ range (n+1), Polynomial.C (c i)*Polynomial.X^i

theorem evalPoly (n : ℕ) (c : Vector) (t : ℝ) :
    (polynomial n c).eval t = evaluate n c 1 t := by
  simp [polynomial,evaluate,Polynomial.eval_finsetSum]

theorem coefficient {n i : ℕ} (hi : i ≤ n) (c : Vector) :
    (polynomial n c).coeff i = c i := by
  simp [polynomial,
    mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem uniqueRow {n : ℕ} {c d : Vector} (h : ∀ t, evaluate n c 1 t = evaluate n d 1 t)
    {i : ℕ} (hi : i ≤ n) : c i = d i := by
  have e : polynomial n c = polynomial n d :=
    Polynomial.funext fun t => by rw [evalPoly,evalPoly,h]
  rw [← coefficient hi c,← coefficient hi d,e]

theorem homogeneousB (r : ℝ) (n : ℕ) : Hom n (fun u v => row (B r u v) n) := by
  simp only [moments,gammaExpansion,S]
  apply combine _ (fun j u v => cell r u v n 0 j)
  intro j _
  by_cases h : 2*j ≤ n
  · have e := ((simple (n-2*j)).both j).scale (G r n 0 j)
    rw [Nat.sub_add_cancel h] at e
    simpa only [cell,zero_add,mul_assoc] using e
  · simpa only [cell,outside r n 0 j (by omega),zero_mul] using blank n

theorem inverseTranslate (r u v : ℝ) : B r v u * E ((r-1)*v) = P r u v := by
  unfold B P
  rw [mul_right_comm,addE,show v-r*u+(r-1)*v = r*(v-u) by ring]

theorem homogeneousP (r : ℝ) (n : ℕ) : Hom n (fun u v => row (P r u v) n) := by
  simp only [← inverseTranslate,binomial,mulE]
  apply combine _ (fun k u v =>
    (n.choose k : ℝ) * ((r-1)*v)^(n-k) * row (B r v u) k)
  intro k hk
  have h := ((homogeneousB r k).swap.raise (n-k)).scale ((n.choose k:ℝ)*(r-1)^(n-k))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))] at h
  simpa only [mul_pow,mul_assoc] using h

def source (r : ℝ) (n : ℕ) : Vector := (homogeneousP r n).choose
def result (r : ℝ) (n : ℕ) : Vector := (homogeneousB r n).choose

theorem sourceEval (r u v : ℝ) (n : ℕ) :
    evaluate n (source r n) u v = row (P r u v) n :=
  (homogeneousP r n).choose_spec u v

theorem resultEval (r u v : ℝ) (n : ℕ) :
    evaluate n (result r n) u v = row (B r u v) n :=
  (homogeneousB r n).choose_spec u v

theorem reflected (r : ℝ) (n i : ℕ) (h : i ≤ n) : result r n i = result r n (n-i) := by
  change result r n i = rev n (result r n) i
  apply uniqueRow _ h
  intro t
  rw [reverse_eval,resultEval,resultEval,moments,moments,symmetry]

end
end EulerGamma
