import Structure

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
variable {N : ℕ}

def localValue (G : SimpleGraph V) (x : V) :=
  ∑ U ∈ pairs G x, mass G (insert x U)

def upperTerm (N : ℕ) (G : SimpleGraph V) (x : V) :=
  rad (G.degree x) ((N:ℝ)-G.degree x)

theorem oneMass {U : Finset V} (f : Ceiling G N) (h : U ∈ pairs G x) :
    mass G (insert x U) ≤ upperTerm N G x ∧
    (Saturated G N → mass G (insert x U) = upperTerm N G x) := by
  obtain ⟨p,q⟩ := mem_powersetCard.mp h
  have z := off p
  obtain ⟨y,w,e,rfl⟩ := card_eq_two.mp q
  have a := (mem_neighborFinset _ _ _).mp (p (show y ∈ ({y,w}:Finset V) by simp))
  have b := (mem_neighborFinset _ _ _).mp (p (show w ∈ ({y,w}:Finset V) by simp))
  rw [mass,sum_insert z,sum_pair e,upperTerm,rad]
  constructor
  · have dy : (G.degree y:ℝ) ≤ (N:ℝ)-G.degree x := by
      have j : (G.degree x:ℝ)+G.degree y ≤ N := by exact_mod_cast f _ _ a
      linarith
    have dw : (G.degree w:ℝ) ≤ (N:ℝ)-G.degree x := by
      have j : (G.degree x:ℝ)+G.degree w ≤ N := by exact_mod_cast f _ _ b
      linarith
    apply Real.sqrt_le_sqrt
    nlinarith [sq_le_sq' (by linarith : -((N:ℝ)-G.degree x) ≤ G.degree y) dy,
      sq_le_sq' (by linarith : -((N:ℝ)-G.degree x) ≤ G.degree w) dw]
  intro s
  have dy : (G.degree x:ℝ)+G.degree y = N := by exact_mod_cast s x y a
  have dw : (G.degree x:ℝ)+G.degree w = N := by exact_mod_cast s x w b
  congr 1
  rw [show (G.degree y:ℝ) = (N:ℝ) - G.degree x by linarith,
      show (G.degree w:ℝ) = (N:ℝ) - G.degree x by linarith]
  ring

theorem choose (d : ℕ) : 2*(d.choose 2:ℝ) = (d:ℝ)*((d:ℝ)-1) := by
  by_cases p : d=0
  · subst d; norm_num
  have j := congrArg (fun t : ℕ => (t:ℝ)) (Nat.two_mul_choose_two d)
  simpa [Nat.cast_sub (by omega : 1 ≤ d)] using j

theorem count (N : ℕ) (G : SimpleGraph V) (x : V) :
    2*(∑ _ ∈ pairs G x, upperTerm N G x) = (G.degree x:ℝ)*g N (G.degree x) := by
  rw [sum_const,nsmul_eq_mul,pairs,card_powersetCard,card_neighborFinset_eq_degree,
    ←mul_assoc,choose,upperTerm,g]
  ring

theorem centersBound (f : Ceiling G N) (x : V) :
    2*localValue G x ≤ (G.degree x:ℝ)*g N (G.degree x) := by
  rw [← count]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun _ p => (oneMass f p).1)) (by norm_num)

theorem centersExact (f : Ceiling G N) (s : Saturated G N) (x : V) :
    2*localValue G x = (G.degree x:ℝ)*g N (G.degree x) := by
  rw [← count,localValue]
  exact congrArg (2*·) (sum_congr rfl (fun _ p => (oneMass f p).2 s))

end
end Triple
