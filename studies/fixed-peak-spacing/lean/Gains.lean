import Marginals
namespace Peak
noncomputable section

theorem niceX {f : Fn} (cf : Continuous f) (d : ℕ) :
    Nice (fun x y => f x * K d x y) :=
  (cf.comp continuous_fst).mul (K_cont d)

theorem niceY {f : Fn} (cf : Continuous f) (d : ℕ) :
    Nice (fun x y => f y * K d x y) :=
  (cf.comp continuous_snd).mul (K_cont d)

variable {a d : ℕ} {L R : List ℕ}

theorem firstMoment (ha : 3 ≤ a) (hl : ∀ c ∈ L, a ≤ c) (R : List ℕ) :
    mu a * pair L R (K a) ≤ pair L R (fun x y => x * K a x y) := by
  rw [pair,pair,←outer_mul]
  exact outer_mono R (continuous_const.mul (outer_cont L (f:=K a) (K_cont a)))
    (outer_cont L (niceX (f:=fun x=>x) continuous_id a)) (fun _ h => lowerEdge ha hl h)

theorem pairLower (ha : 3 ≤ a) (hl : ∀ c ∈ L, a ≤ c) (hr : ∀ c ∈ R, a ≤ c) :
    2*mu a * pair L R (K a) ≤ a * pair L R (K (a+1)) := by
  have x := firstMoment ha hl R
  have y : mu a * pair L R (K a) ≤ pair L R (fun x y => y * K a x y) := by
    rw [pair_symm,pair_flip L R (niceY (f:=fun x=>x) continuous_id a)]
    have b : (fun y x => y * K a x y)=(fun y x => y * K a y x) := by
      funext y x; rw [K_symm a x y]
    rw [b]; exact firstMoment ha hr L
  rw [two_mul,add_mul]
  refine (add_le_add x y).trans ?_
  rw [←pair_add L R (niceX (f:=fun x=>x) continuous_id a) (niceY (f:=fun x=>x) continuous_id a),← pair_mul]
  apply pair_mono
  · exact (show Continuous _ from niceX (f:=fun x=>x) continuous_id a).add (niceY (f:=fun x=>x) continuous_id a)
  · exact niceX continuous_const (a+1)
  intro x hx y hy
  rw [←add_mul]
  exact K_step_lo (by omega) hx hy

theorem pairUpper (hd : 2 ≤ d) (L R : List ℕ) :
    d * pair L R (K (d+1)) ≤ 2 * pair L R (K d) := by
  rw [←pair_mul,←pair_mul]
  exact pair_mono _ _ (niceX continuous_const _) (niceX continuous_const _)
    fun _ hx _ hy => K_step_hi hd hx hy

theorem sharpLeft (ha : 3 ≤ a) (hL : L ≠ []) (hl : ∀ c ∈ L, 3 ≤ c ∧ c ≤ a+2)
    (R : List ℕ) :
    ((a+1:ℕ) : ℝ) * pair L R (K (a+1+1)) ≤ upperM a * pair L R (K (a+1)) := by
  refine le_trans (b:=pair L R (fun x y => envelope x * K (a+1) x y)) ?_ ?_
  · rw [← pair_mul]
    apply pair_mono L R (niceX continuous_const _) (niceX envelope_cont _)
    intro x hx y hy
    refine (K_step_sharp (d:=a+1) (by omega) hx hy).trans ?_
    apply mul_le_mul_of_nonneg_right _ (K_nonneg _ hx.1 hy.1)
    apply add_le_add_right
    have c : (3:ℝ) ≤ a := by exact_mod_cast ha
    exact div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr hx.2) 3) (by norm_num)
      (by push_cast;linarith)
  rw [pair,pair,←outer_mul]
  exact outer_mono R (outer_cont L (niceX envelope_cont _))
    (continuous_const.mul (outer_cont L (f:=K (a+1)) (K_cont _)))
    fun _ h => upperEdge ha hL hl h

theorem pairSharp (ha : 3 ≤ a) (h : L≠[] ∨ R≠[])
    (hl : ∀ c ∈ L, 3 ≤ c ∧ c ≤ a+2) (hr : ∀ c ∈ R, 3 ≤ c ∧ c ≤ a+2) :
    ((a+1:ℕ) : ℝ) * pair L R (K (a+1+1)) ≤ upperM a * pair L R (K (a+1)) := by
  rcases h with h|h
  · exact sharpLeft ha h hl R
  rw [pair_symm L R,pair_symm L R]
  exact sharpLeft ha h hr L

end
end Peak
