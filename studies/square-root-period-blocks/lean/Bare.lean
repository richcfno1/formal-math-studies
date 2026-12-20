import Offsets

namespace Center

/-- A bare square or higher power cannot fill a whole side of the
period, without the extra digit 1 of Theorem 5. -/
theorem bare_impossible {v : List ℤ} (hv : good v) (hne : v ≠ []) {k : ℕ} (hk : 2 ≤ k)
    {a D : ℤ} (ha : 8 ≤ a) :
    ¬ showsBlock a D (shifted (copies v k) a (-1)) := by
  intro h
  have he := (offset_condition (copies_good hv _) (copies_ne hne (by omega : 0 < k))
    (by norm_num;exact ha) h).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hj : 0 < j := by omega
  let P := mat (copies v j)
  let A := mat v
  let B := mat (copies v (j+1))
  have hh : B.r=2*B.q+(-1)*B.p := he
  have hu : det B ^ 2=1 := unimodular _
  have hg := copies_good hv j
  have hpp : 0 < P.p := (bounds hg).1
  have hpr : 0 < P.r := (nonempty_cols hg (copies_ne hne hj)).1
  have hap : 0 < A.p := (bounds hv).1
  have haq : 0 < A.q := by
    have := (nonempty_cols (rev_good hv) (by simpa using hne)).1
    simpa [mat_reverse,tr] using this
  have har : 0 < A.r := (nonempty_cols hv hne).1
  have has : 0 ≤ A.s := (bounds hv).2.2.2.1
  obtain ⟨x,y,hx,hs⟩ := positive_factor hv j
  have hq : B.q=x*A.q := by unfold B A;rw [hs];rfl
  have hr : B.r=x*A.r := by unfold B A;rw [hs];rfl
  let z := (2*A.q-A.r)*B.s-A.q*B.r
  have hz : det B=x*z := by
    unfold det z
    have hp : B.p=x*(2*A.q-A.r) := by nlinarith
    rw [hp,hq];ring
  rw [hz] at hu
  have hu' : x*z=1 ∨ x*z= -1 := by
    have hh' : (x*z-1)*(x*z+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh' with h'|h' <;> omega
  have hx1 : x=1 := by
    by_contra hc
    have hx' : 2 ≤ x := by omega
    rcases (by omega : z ≤ -1 ∨ z=0 ∨ 1 ≤ z) with h'|h'|h' <;>
      rcases hu' with h''|h'' <;> nlinarith
  have hbp : B=mul A P := by unfold A B P;rw [copies_step,mat_append]
  have hs0 : A.s=0 := by
    rw [hbp,hx1,one_mul] at hr
    simp only [mul] at hr
    by_contra hc
    have hsp : 0 < A.s := by omega
    nlinarith
  have hae : det A ^ 2=1 := unimodular _
  simp only [det,hs0,mul_zero,zero_sub,neg_sq] at hae
  have ha1 : A.q=1 := by
    have hqr : 1 ≤ A.q*A.r := by nlinarith
    have hqr' : A.q*A.r=1 := by nlinarith
    nlinarith
  have hp : 2 ≤ B.p := by
    rw [hbp];simp only [mul];nlinarith
  rw [hx1,one_mul,ha1] at hq
  rw [hx1,one_mul] at hr
  omega

end Center
