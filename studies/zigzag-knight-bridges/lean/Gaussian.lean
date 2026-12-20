import Parity

open Finset
namespace Zigzag
noncomputable section

open Filter Topology

/-- Moment recurrence for a centred Gaussian of variance q^3. -/
def gauss : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | m+2 => ((m:ℝ)+1)*q^3*gauss m

theorem gauss_step (m : ℕ) (z : ℝ) (f : Fn) :
    (∑ j ∈ range m, limitFactor m j *
      (gauss j * tilted (fun x y z => f x y z * J x y z) q 0 z)) =
      gauss (m+1) * f q 0 z := by
  cases m with
  | zero => simp [gauss]
  | succ m =>
    rw [sum_limitFactor,tilted_at,J,L_at,gauss]
    have h := q_pos.ne'
    field_simp

theorem side_moments (z : ℝ) (m : ℕ) {f : Fn} (hf : Test f) :
    Tendsto (fun n => M n m f) (side z) (𝓝 (gauss m * f q 0 z)) := by
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    cases m with
    | zero =>
      have he (n : ℕ) : centered n 0 f = f := by funext x y z; simp [centered]
      simpa [M,he,gauss] using side_first hf z
    | succ k =>
      let h : Fn := fun x y z => f x y z * J x y z
      have hh : Test h := hf.mul test_J
      obtain ⟨d,hd,D⟩ := difference hh
      have H (x y z : ℝ) (hx : 0 ≤ x) : L x * h x y z = f x y z := by
        have h0 := (L_pos hx).ne'
        unfold h J
        field_simp
      have H1 := ih k (by omega) (test_T (Test.const 0) hh hd)
      have H2 := ((sigma_limit z).div_const 2).mul H1
      have HT : Test (tilted h) := test_up.mul (test_shift hh)
      have H3 := tendsto_finsetSum (range k) (fun j hj =>
        (factor_limit k j z).mul (ih j (by rw [mem_range] at hj; omega) HT))
      have H4 := H2.add H3
      simp only [zero_div,zero_mul,zero_add] at H4
      unfold h at H4
      rw [gauss_step] at H4
      exact H4.congr' ((side_event z).mono fun _ hn => (moment_identity hn.1 k H D).symm)

def centeredMoment (n m : ℕ) : ℝ :=
  avg n fun i => (((i:ℝ)-alpha*n) / Real.sqrt n)^m

theorem Z_eq {n : ℕ} (hn : 5 ≤ n) (i : ℕ) :
    Z n (s n i) = ((i:ℝ)-alpha*n) / Real.sqrt n := by
  have h : Real.sqrt n ≠ 0 := by positivity
  have h0 : (n:ℝ) ≠ 0 := by positivity
  unfold Z s alpha
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem gaussian_moments (m : ℕ) :
    Tendsto (fun n => centeredMoment n m) atTop (𝓝 (gauss m)) := by
  have H (z : ℝ) : Tendsto (fun n => centeredMoment n m) (side z) (𝓝 (gauss m)) := by
    have HH := side_moments z m (Test.const 1)
    rw [mul_one] at HH
    apply HH.congr'
    refine (side_event z).mono fun n hn => ?_
    simp [M,E,centered,centeredMoment,Z_eq hn.1]
  rw [← join_sides,tendsto_sup]
  exact ⟨H 0,H 1⟩

end
end Zigzag
