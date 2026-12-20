import Early
namespace GraphBell
noncomputable section

def defect (i : ℕ) : Prop :=
  1 ≤ a i ∧ 1 ≤ a (i+1) ∧ 1 ≤ a (i+2) ∧
   ((a (i+1)+1/2)^2 < (a i-1/2)*(a (i+2)-1/2) ∨
    (a i+1/2)*(a (i+2)+1/2) < (a (i+1)-1/2)^2)

theorem box {x y : ℝ} (hx : 1 ≤ x) (h : |x-y| ≤ 1/2) :
    x-1/2 ≤ y ∧ y ≤ x+1/2 ∧ 0 ≤ x-1/2 ∧ 0 ≤ y := by
  have hv := abs_le.mp h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem localFail {n i : ℕ} {s r : ℝ} (hf : Fit n s r (1/2)) (hi : n ≤ i)
    (hu : i ≤ n + 6) (hd : defect i) : False := by
  obtain ⟨h0,h1,h2,hd⟩ := hd
  obtain ⟨l0,u0,t0,p0⟩ := box h0 (hf i hi (by omega))
  obtain ⟨l1,u1,t1,p1⟩ := box h1 (hf _ (by omega) (by omega))
  obtain ⟨l2,u2,t2,p2⟩ := box h2 (hf _ (by omega) (by omega))
  have he : (s*r^(i+1))^2 = (s*r^i)*(s*r^(i+2)) := by ring
  rcases hd with h | h
  · have w := mul_le_mul l0 l2 t2 p0
    rw [← he] at w
    exact (not_le_of_gt h) (w.trans (pow_le_pow_left₀ p1 u1 2))
  · have w := mul_le_mul u0 u2 p2 (le_trans p0 u0)
    rw [← he] at w
    exact (not_le_of_gt h) ((pow_le_pow_left₀ t1 l1 2).trans w)

theorem gap6 : defect 6 := by
  norm_num [defect,init6,init7,init8]

theorem gap13 : defect 13 := by
  norm_num [defect,val13,val14,val15]

theorem gap20 : defect 20 := by
  norm_num [defect,val20,val21,val22]

theorem gap27 : defect 27 := by
  norm_num [defect,val27,val28,val29]

theorem gap34 : defect 34 := by
  norm_num [defect,val34,val35,val36]

theorem gap41 : defect 41 := by
  norm_num [defect,val41,val42,val43]

theorem gap48 : defect 48 := by
  norm_num [defect,val48,val49,val50]

theorem never (n : ℕ) (s r : ℝ) : ¬Fit n s r (1/2) := by
  intro h
  by_cases h6 : n ≤ 6
  · exact localFail h h6 (by omega) gap6
  by_cases h13 : n ≤ 13
  · exact localFail h h13 (by omega) gap13
  by_cases h20 : n ≤ 20
  · exact localFail h h20 (by omega) gap20
  by_cases h27 : n ≤ 27
  · exact localFail h h27 (by omega) gap27
  by_cases h34 : n ≤ 34
  · exact localFail h h34 (by omega) gap34
  by_cases h41 : n ≤ 41
  · exact localFail h h41 (by omega) gap41
  by_cases h48 : n ≤ 48
  · exact localFail h h48 (by omega) gap48
  exact later (by omega) s r h

theorem everyNine (n : ℕ) (s r : ℝ) :
    ∃ m, n ≤ m ∧ m ≤ n+8 ∧ 1/2 < |(bell 3 m : ℝ) - s*r^m| := by
  by_contra! h
  exact never n s r h

theorem kThree : ¬Quasigeometric (bell 3) := by
  rintro ⟨s,r,N,_,h⟩
  exact never N s r (fun m hm _ => h m hm)

theorem duncanPeele : ¬Conjecture41 := fun h => kThree (tailEquiv.mp h 3)
end
end GraphBell
