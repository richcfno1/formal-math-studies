import Recognition

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem valueThree (n : ℕ) : rate n 3 < ((n:ℝ)-4)*base+12 := by
  have a : w 3 1 1 < 3.4 := by norm_num [w,Real.sqrt_lt]
  have b : w 3 2 1 < 3.8 := by norm_num [w,Real.sqrt_lt]
  have c : w 2 3 2 < 4.2 := by norm_num [w,Real.sqrt_lt]
  rw [rate,gain,crown,show Nat.choose (3-1) 2=1 by decide]
  push_cast
  linarith [lossBounds,baseBounds]

theorem trivialW (D a b : ℕ) : (D:ℝ) ≤ w D a b := by
  unfold w
  rw [Real.le_sqrt (by positivity) (by positivity)]
  linarith [sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]

theorem crownLarge {D : ℕ} (d : 4 ≤ D) : 6*(D:ℝ) ≤ crown D := by
  have a : (3:ℝ) ≤ ((D-1).choose 2:ℝ) := by
    exact_mod_cast (show 3 ≤ (D-1).choose 2 from
      (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose _ (by omega)))
  have s : (4:ℝ) ≤ D := by exact_mod_cast d
  have b : (3:ℝ) ≤ (D:ℝ)-1 := by linarith
  unfold crown
  linarith [mul_le_mul a (trivialW D 1 1) (by positivity) (by positivity),
    mul_le_mul b (trivialW D 2 1) (by positivity) (by linarith)]

theorem compare {n D : ℕ} (d : 4 ≤ D) : rate n 3 < rate n D := by
  have r : (4:ℝ) ≤ D := by exact_mod_cast d
  apply (valueThree n).trans
  unfold rate
  have g := gainBounds (show 3 ≤ D by omega)
  nlinarith [baseBounds,crownLarge d]

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem starBound (R : Rooted G) (s : 6 ≤ Fintype.card V) (m : G.degree R.root+1=Fintype.card V) :
    rate (Fintype.card V) 3 < TSO G := by
  let D := G.degree R.root
  have d : 5 ≤ D := by unfold D; omega
  have u : (5:ℝ) ≤ D := by exact_mod_cast d
  have v : (D:ℝ)+1=Fintype.card V := by exact_mod_cast m
  have a : (6:ℝ) ≤ (D.choose 2:ℝ) := by
    exact_mod_cast (show 6 ≤ D.choose 2 from
      (show 6 ≤ Nat.choose 4 2 by decide).trans (Nat.choose_le_choose _ (by omega)))
  have b : 6*(D:ℝ) ≤ charge G R.root := by
    have j := pairLower (G:=G) (x:=R.root) (Subset.refl _) (fun z _ => degreePos R.tree (by omega) z)
    rw [card_neighborFinset_eq_degree] at j
    exact (mul_le_mul a (trivialW D 1 1) (by positivity) (by positivity)).trans j
  have c : 0 ≤ ∑ x ∈ R.tail, charge G x := by
    exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  apply (valueThree _).trans
  rw [R.splitTSO,← v]
  nlinarith [baseBounds]

theorem uniform (h : G.IsTree) (s : 6 ≤ Fintype.card V) (x : V)
    (d : 4 ≤ G.degree x) : rate (Fintype.card V) 3 < TSO G := by
  obtain ⟨R,rfl⟩ := rootAt h x
  have k := G.degree_lt_card_verts R.root
  by_cases m : G.degree R.root+1=Fintype.card V
  · exact starBound R s m
  exact (compare d).trans_le (R.lower (by omega) (by omega))

end
end Spider
