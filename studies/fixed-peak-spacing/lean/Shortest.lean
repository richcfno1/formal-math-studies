import Gains
namespace Peak
noncomputable section
variable {x y : ℝ}

theorem minInt (hy : y ∈ U) : I (fun x => min x y) = (2-y)*I (fun x => x*y) := by
  have c : Continuous (fun x : ℝ => min x y) := continuous_id.min continuous_const
  have p : (∫ x in (0:ℝ)..y, min x y) = ∫ x in (0:ℝ)..y, x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hy.1]
    exact fun _ h => min_eq_left h.2
  have q : (∫ x in y..(1:ℝ), min x y) = ∫ _x in y..(1:ℝ), y := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hy.2]
    exact fun _ h => min_eq_right h.1
  rw [I_rmul,I,I,← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 y) (c.intervalIntegrable y 1),p,q,
    integral_id,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem shortBound (L : List ℕ) (hy : y ∈ U) :
    outer L (fun x => min x y) ≤ (2-y)*outer L (fun x => x*y) := by
  have z := hy.1
  have u := hy.2
  have p : 0 < 2-y := by linarith
  by_cases hl : L=[]
  · rw [hl,outer_empty,outer_empty,min_eq_right u]; nlinarith
  let t := 1/(2-y)
  have ht : t ∈ U := ⟨one_div_nonneg.mpr p.le,(div_le_iff₀ p).mpr (by linarith)⟩
  let F := tailWeight L
  have c : Continuous F := weightCont L
  have h (x : ℝ) (hx : x ∈ V) :
      F x * min x y - (2-y)*(F x*(x*y)) ≤ F t * (min x y - (2-y)*(x*y)) := by
    rw [mul_left_comm (2-y) (F x),←mul_sub]
    rcases le_total x t with r|r
    · apply mul_le_mul_of_nonneg_right (tailMono L (V.U hx) ht r)
      apply sub_nonneg.mpr
      apply le_min
      · nlinarith only [mul_le_mul_of_nonneg_left (show (2-y)*y ≤ 1 by nlinarith [sq_nonneg (y-1)]) hx.1.le]
      · nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ p).mp r) z]
    apply mul_le_mul_of_nonpos_right (tailMono L ht (V.U hx) r)
    apply sub_nonpos.mpr
    refine (min_le_right x y).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp r) z]
  have b := I_le (f:=fun x => F x * min x y - (2-y)*(F x*(x*y)))
    (g:=fun x => F t * (min x y - (2-y)*(x*y))) (by fun_prop) (by fun_prop) h
  rw [I_sub (by fun_prop) (by fun_prop),I_mul,I_mul,I_sub (by fun_prop) (by fun_prop),
    I_mul,minInt hy,sub_self,mul_zero] at b
  rw [outer_full hl,outer_full hl]
  exact sub_nonpos.mp b

theorem outerFirst (L : List ℕ) :
    2/3*outer L (fun x => x) ≤ outer L (fun x => x*x) := by
  by_cases h : L=[]
  · rw [h,outer_empty,outer_empty];norm_num
  let F := fun x => tailWeight L x * x
  have ht : (2/3:ℝ) ∈ V := by norm_num [V]
  have cmp : Up F (fun x => x) := by
    intro x hx y hy le
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_right (tailMono L (V.U hx) (V.U hy) le)
      (mul_nonneg hx.1.le hy.1.le)]
  have c : Continuous F := (weightCont L).mul continuous_id
  have t := meanLower c continuous_id cmp ht
    (mul_nonneg (tailNN L (V.U ht)) ht.1.le) ht.1 (by
      change 2/3 * I (fun x => x) ≤ I (fun x => x*x)
      have r := Upper.monomial 1
      have s := Upper.monomial 2
      norm_num [sq] at r s
      rw [r,s]; norm_num)
  rw [outer_full h,outer_full h]
  convert t using 1
  · rfl
  apply congrArg I
  funext x
  unfold F tailWeight
  ring


theorem pairThree (L R : List ℕ) :
    pair L R (K 3) = outer L (fun x => x) * outer R (fun y => y) := by
  simp_rw [pair,K_three,outer_rmul L (fun x => x)]
  exact outer_mul R (fun y => y) _

theorem pairTwo (L R : List ℕ) : (3/4)*pair L R (K 2) ≤ pair L R (K 3) := by
  let B := outer L (fun x => x)
  have hp : 0 ≤ B := by
    unfold B outer
    split
    · exact zero_le_one
    have b := I_le (f:=fun _ => (0:ℝ)) (g:=fun x => chain L x 1 * x)
      continuous_const ((weightCont L).mul continuous_id)
      (fun _ h => mul_nonneg (tailNN L (V.U h)) h.1.le)
    simpa [I] using b
  have r : pair L R (K 2) ≤ outer R (fun y => B * (2*y + (-1)*(y*y))) := by
    apply outer_mono R (outer_cont L (f:=K 2) (K_cont 2)) (by fun_prop)
    intro y hy
    simp_rw [K_two]
    refine (shortBound L hy).trans ?_
    rw [outer_rmul]
    unfold B; exact le_of_eq (by ring)
  rw [outer_mul,outer_add R (by fun_prop) (by fun_prop),outer_mul,outer_mul] at r
  rw [pairThree]
  change _ ≤ B * _
  nlinarith only [r,mul_le_mul_of_nonneg_left (outerFirst R) hp]

end
end Peak
