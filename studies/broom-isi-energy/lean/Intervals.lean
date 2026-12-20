import Blocks

/-! Real roots by sign changes at exact rational endpoints. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section
theorem continuous_cubic (c : ℝ) : Continuous (cubic c) := by
  unfold cubic
  exact ((continuous_id'.pow 2).sub continuous_const |>.mul
    (continuous_id'.sub continuous_const)).sub (continuous_const.mul continuous_id')

theorem continuous_quartic (c : ℝ) : Continuous (quartic c) := by
  unfold quartic
  have h : Continuous (fun x : ℝ => x-c) := continuous_id'.sub continuous_const
  exact (((continuous_id'.pow 2).sub continuous_const).mul
    ((continuous_id'.mul h).sub continuous_const)).sub
      ((continuous_const.mul continuous_id').mul h)

theorem bracket {p : ℝ → ℝ} (h : Continuous p) (a b : ℝ) (le : a ≤ b)
    (test : (p a ≤ 0 ∧ 0 ≤ p b) ∨ (p b ≤ 0 ∧ 0 ≤ p a)) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ p x=0 := by
  have u : (0:ℝ) ∈ p '' Set.Icc a b := by
    rcases test with t|t
    · exact intermediate_value_Icc le h.continuousOn t
    · exact intermediate_value_Icc' le h.continuousOn t
  obtain ⟨x,⟨l,r⟩,q⟩ := u
  exact ⟨x,l,r,q⟩

set_option maxHeartbeats 2500000 in
theorem bounds2pos : ∃ f : Frame 2 10, 14487/1000 ≤ f.total ∧ f.total ≤ 14490/1000 := by
  obtain ⟨x0,l0,h0,e0⟩ := bracket (continuous_cubic 10)
    (-2245/1000) (-2244/1000) (by norm_num) (by norm_num [cubic])
  obtain ⟨x1,l1,h1,e1⟩ := bracket (continuous_cubic 10)
    (1527/1000) (1528/1000) (by norm_num) (by norm_num [cubic])
  obtain ⟨x2,l2,h2,e2⟩ := bracket (continuous_cubic 10)
    (10716/1000) (10717/1000) (by norm_num) (by norm_num [cubic])
  let a : Z → ℝ := ![x0,x1,x2,0,0,0,0]
  have root (i : Z) (s : i.val ≤ 2) : poly 2 10 (a i) = 0 := by
    fin_cases i <;> norm_num at s <;> simp [a,poly,e0,e1,e2]
  have zero (i : Z) : a i = 0 ↔ 2 < i.val := by
    fin_cases i <;> norm_num [a] <;> linarith
  have diff (i j : Z) (ne : i ≠ j) (eq : a i = a j) :
      2 < i.val ∧ 2 < j.val := by
    by_cases h : a i = 0
    · exact ⟨(zero i).mp h,(zero j).mp (eq.symm.trans h)⟩
    have u := mt (zero i).mpr h
    have w := mt (zero j).mpr (show a j ≠ 0 by rwa [← eq])
    fin_cases i <;> norm_num at u <;> fin_cases j <;> norm_num at w <;>
      first | contradiction | (norm_num [a] at eq;linarith)
  let r : Cert 2 10 := ⟨a,root,zero,diff⟩
  refine ⟨basis 2 (by simp) 10 r,?_⟩
  change 14487/1000 ≤ ∑ i, |a i| ∧ (∑ i, |a i|) ≤ 14490/1000
  have z0 : |x0| = -x0 := abs_of_neg (by linarith)
  have z1 : |x1| = x1 := abs_of_nonneg (by linarith)
  have z2 : |x2| = x2 := abs_of_nonneg (by linarith)
  simp [Fin.sum_univ_succ,a,z0,z1,z2]
  constructor <;> linarith

set_option maxHeartbeats 2500000 in
theorem bounds2neg : ∃ f : Frame 2 (-5/2), 8001/1000 ≤ f.total ∧ f.total ≤ 8004/1000 := by
  obtain ⟨x0,l0,h0,e0⟩ := bracket (continuous_cubic (-5/2))
    (-4512/1000) (-4511/1000) (by norm_num) (by norm_num [cubic])
  obtain ⟨x1,l1,h1,e1⟩ := bracket (continuous_cubic (-5/2))
    (-740/1000) (-739/1000) (by norm_num) (by norm_num [cubic])
  obtain ⟨x2,l2,h2,e2⟩ := bracket (continuous_cubic (-5/2))
    (2751/1000) (2752/1000) (by norm_num) (by norm_num [cubic])
  let a : Z → ℝ := ![x0,x1,x2,0,0,0,0]
  have root (i : Z) (s : i.val ≤ 2) : poly 2 (-5/2) (a i) = 0 := by
    fin_cases i <;> norm_num at s <;> simp [a,poly,e0,e1,e2]
  have zero (i : Z) : a i = 0 ↔ 2 < i.val := by
    fin_cases i <;> norm_num [a] <;> linarith
  have diff (i j : Z) (ne : i ≠ j) (eq : a i = a j) :
      2 < i.val ∧ 2 < j.val := by
    by_cases h : a i = 0
    · exact ⟨(zero i).mp h,(zero j).mp (eq.symm.trans h)⟩
    have u := mt (zero i).mpr h
    have w := mt (zero j).mpr (show a j ≠ 0 by rwa [← eq])
    fin_cases i <;> norm_num at u <;> fin_cases j <;> norm_num at w <;>
      first | contradiction | (norm_num [a] at eq;linarith)
  let r : Cert 2 (-5/2) := ⟨a,root,zero,diff⟩
  refine ⟨basis 2 (by simp) (-5/2) r,?_⟩
  change 8001/1000 ≤ ∑ i, |a i| ∧ (∑ i, |a i|) ≤ 8004/1000
  have z0 : |x0| = -x0 := abs_of_neg (by linarith)
  have z1 : |x1| = -x1 := abs_of_neg (by linarith)
  have z2 : |x2| = x2 := abs_of_nonneg (by linarith)
  simp [Fin.sum_univ_succ,a,z0,z1,z2]
  constructor <;> linarith

set_option maxHeartbeats 2500000 in
theorem bounds3pos : ∃ f : Frame 3 10, 14696/1000 ≤ f.total ∧ f.total ≤ 14700/1000 := by
  obtain ⟨x0,l0,h0,e0⟩ := bracket (continuous_quartic 10)
    (-2233/1000) (-2232/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x1,l1,h1,e1⟩ := bracket (continuous_quartic 10)
    (-117/1000) (-116/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x2,l2,h2,e2⟩ := bracket (continuous_quartic 10)
    (2144/1000) (2145/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x3,l3,h3,e3⟩ := bracket (continuous_quartic 10)
    (10204/1000) (10205/1000) (by norm_num) (by norm_num [quartic])
  let a : Z → ℝ := ![x0,x1,x2,x3,0,0,0]
  have root (i : Z) (s : i.val ≤ 3) : poly 3 10 (a i) = 0 := by
    fin_cases i <;> norm_num at s <;> simp [a,poly,e0,e1,e2,e3]
  have zero (i : Z) : a i = 0 ↔ 3 < i.val := by
    fin_cases i <;> norm_num [a] <;> linarith
  have diff (i j : Z) (ne : i ≠ j) (eq : a i = a j) :
      3 < i.val ∧ 3 < j.val := by
    by_cases h : a i = 0
    · exact ⟨(zero i).mp h,(zero j).mp (eq.symm.trans h)⟩
    have u := mt (zero i).mpr h
    have w := mt (zero j).mpr (show a j ≠ 0 by rwa [← eq])
    fin_cases i <;> norm_num at u <;> fin_cases j <;> norm_num at w <;>
      first | contradiction | (norm_num [a] at eq;linarith)
  let r : Cert 3 10 := ⟨a,root,zero,diff⟩
  refine ⟨basis 3 (by simp) 10 r,?_⟩
  change 14696/1000 ≤ ∑ i, |a i| ∧ (∑ i, |a i|) ≤ 14700/1000
  have z0 : |x0| = -x0 := abs_of_neg (by linarith)
  have z1 : |x1| = -x1 := abs_of_neg (by linarith)
  have z2 : |x2| = x2 := abs_of_nonneg (by linarith)
  have z3 : |x3| = x3 := abs_of_nonneg (by linarith)
  simp [Fin.sum_univ_succ,a,z0,z1,z2,z3]
  constructor <;> linarith

set_option maxHeartbeats 2500000 in
theorem bounds3neg : ∃ f : Frame 3 (-5/2), 7887/1000 ≤ f.total ∧ f.total ≤ 7891/1000 := by
  obtain ⟨x0,l0,h0,e0⟩ := bracket (continuous_quartic (-5/2))
    (-3318/1000) (-3317/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x1,l1,h1,e1⟩ := bracket (continuous_quartic (-5/2))
    (-1877/1000) (-1876/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x2,l2,h2,e2⟩ := bracket (continuous_quartic (-5/2))
    (396/1000) (397/1000) (by norm_num) (by norm_num [quartic])
  obtain ⟨x3,l3,h3,e3⟩ := bracket (continuous_quartic (-5/2))
    (2298/1000) (2299/1000) (by norm_num) (by norm_num [quartic])
  let a : Z → ℝ := ![x0,x1,x2,x3,0,0,0]
  have root (i : Z) (s : i.val ≤ 3) : poly 3 (-5/2) (a i) = 0 := by
    fin_cases i <;> norm_num at s <;> simp [a,poly,e0,e1,e2,e3]
  have zero (i : Z) : a i = 0 ↔ 3 < i.val := by
    fin_cases i <;> norm_num [a] <;> linarith
  have diff (i j : Z) (ne : i ≠ j) (eq : a i = a j) :
      3 < i.val ∧ 3 < j.val := by
    by_cases h : a i = 0
    · exact ⟨(zero i).mp h,(zero j).mp (eq.symm.trans h)⟩
    have u := mt (zero i).mpr h
    have w := mt (zero j).mpr (show a j ≠ 0 by rwa [← eq])
    fin_cases i <;> norm_num at u <;> fin_cases j <;> norm_num at w <;>
      first | contradiction | (norm_num [a] at eq;linarith)
  let r : Cert 3 (-5/2) := ⟨a,root,zero,diff⟩
  refine ⟨basis 3 (by simp) (-5/2) r,?_⟩
  change 7887/1000 ≤ ∑ i, |a i| ∧ (∑ i, |a i|) ≤ 7891/1000
  have z0 : |x0| = -x0 := abs_of_neg (by linarith)
  have z1 : |x1| = -x1 := abs_of_neg (by linarith)
  have z2 : |x2| = x2 := abs_of_nonneg (by linarith)
  have z3 : |x3| = x3 := abs_of_nonneg (by linarith)
  simp [Fin.sum_univ_succ,a,z0,z1,z2,z3]
  constructor <;> linarith

end
end ISI
