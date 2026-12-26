import PairReduction
import Mathlib.Tactic.FinCases

/-! # A worst-case intermediate mixture can be supported on two sites -/
namespace Projective
open Finset Matrix
noncomputable section
variable {I J K : Type}

def stretch (A : Matrix I J ℝ) (d : J → ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => A i j*d j

def mix [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (d : J → ℝ) : Matrix I K ℝ :=
  stretch A d * B

variable {A : Matrix I J ℝ} {B : Matrix J K ℝ} {d : J → ℝ}

theorem pos_stretch (h : Positive A) (hd : ∀ j, 0 < d j) : Positive (stretch A d) :=
  fun i j => mul_pos (h i j) (hd j)

theorem gap_stretch (a : ℝ) (i j : I) (k l : J) :
    gap (stretch A d) a i j k l = d k*d l*gap A a i j k l := by
  simp only [gap,stretch,of_apply]
  ring

theorem tau_stretch [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (h : Positive A) (hd : ∀ j, 0 < d j) : tau (stretch A d) = tau A := by
  obtain ⟨⟨_,h₁,h₂,h₃⟩,i,j,k,l,he⟩ := tau_exact h
  apply exact_unique (tau_exact (pos_stretch h hd))
  refine ⟨⟨pos_stretch h hd,h₁,h₂,?_⟩,i,j,k,l,?_⟩
  · intro r s t u
    rw [gap_stretch]
    exact mul_nonneg (mul_pos (hd t) (hd u)).le (h₃ r s t u)
  · rw [gap_stretch,he,mul_zero]

theorem mix_entry [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (d : J → ℝ)
    (i : I) (k : K) : mix A B d i k = ∑ j, d j * (A i j * B j k) := by
  simp only [mix,Matrix.mul_apply,stretch,of_apply]
  exact sum_congr rfl fun j _ => by ring

theorem pos_mix [Fintype J] (hA : Positive A) (hB : Positive B) (hd : Gate d) :
    Positive (mix A B d) := by
  intro i k
  rw [mix_entry]
  obtain ⟨j,hj⟩ := hd.2
  exact (sum_pos_iff_of_nonneg (fun m _ => mul_nonneg (hd.1 m)
    (mul_pos (hA i m) (hB m k)).le)).mpr ⟨j,mem_univ _,mul_pos hj (mul_pos (hA i j) (hB j k))⟩

/-- A row or column selector may repeat an index. -/
def slice (A : Matrix I J ℝ) (r : Fin 2 → I) (s : Fin 2 → J) : Matrix (Fin 2) (Fin 2) ℝ :=
  A.submatrix r s

theorem pos_slice (hA : Positive A) (r : Fin 2 → I) (s : Fin 2 → J) : Positive (slice A r s) :=
  fun i j => hA (r i) (s j)

variable [Fintype J]

theorem pair_reduction (hA : Positive A) (hB : Positive B) (hd : Gate d)
    {i j : I} {k l : K} {a : ℝ} (he : gap (mix A B d) a i j k l = 0) :
    ∃ s : Fin 2 → J, ∃ t : Fin 2 → ℝ, (∀ u, 0 < t u) ∧
      gap (mix (A.submatrix id s) (B.submatrix s id) t) a i j k l ≤ 0 := by
  let M := mix A B d
  let f := fun m => M j l * (A i m*B m l) - M i l * (A j m*B m l)
  let g := fun m => (1-a)^2*M j l * (A i m*B m k) - (1+a)^2*M i l * (A j m*B m k)
  have aux (c e : ℝ) (t : K) :
      ∑ m, d m*(c*(A i m*B m t)-e*(A j m*B m t)) = c*M i t - e*M j t := by
    simp only [M,mix_entry,mul_sum,mul_sub,sum_sub_distrib]
    congr 1 <;> exact sum_congr rfl fun m _ => by ring
  have hf : ∑ m, d m*f m = 0 := by unfold f; rw [aux]; ring
  have hg : ∑ m, d m*g m = 0 := by
    unfold g
    rw [aux]
    change gap M a i j k l = 0 at he
    unfold gap at he
    linarith only [he]
  obtain ⟨p,q,u,v,hu,hv,hf',hg'⟩ := two_atoms hd hf hg
  let s : Fin 2 → J := ![p,q]
  let t : Fin 2 → ℝ := ![u,v]
  let N := mix (A.submatrix id s) (B.submatrix s id) t
  have ht (r : Fin 2) : 0 < t r := by
    fin_cases r
    · exact hu
    · exact hv
  have hn : Positive N := pos_mix (fun i r => hA i (s r)) (fun r l => hB (s r) l)
    ⟨fun r => (ht r).le,0,ht 0⟩
  refine ⟨s,t,ht,?_⟩
  have e (r : I) (c : K) : N r c = u*(A r p*B p c)+v*(A r q*B q c) := by
    unfold N
    rw [mix_entry,Fin.sum_univ_two]
    rfl
  have h₁ : M j l * N i l = M i l * N j l := by
    rw [e,e]
    unfold f at hf'
    linarith only [hf']
  have h₂ : 0 ≤ (1-a)^2*M j l*N i k - (1+a)^2*M i l*N j k := by
    rw [e,e]
    unfold g at hg'
    linarith only [hg']
  change gap N a i j k l ≤ 0
  apply le_of_mul_le_mul_left _ (pos_mix hA hB hd j l)
  change M j l * gap N a i j k l ≤ _
  unfold gap
  linarith only [mul_nonneg (hn j l).le h₂,congrArg (fun z => (1+a)^2*N j k*z) h₁]

end
end Projective
