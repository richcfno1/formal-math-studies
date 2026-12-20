import Ordering
namespace Peak
noncomputable section

def mu (a : ℕ) : ℝ := if a=3 then 3/4 else if a=4 then 473/625 else 1-1/(a:ℝ)
def lowerWeight (a : ℕ) (x : ℝ) : ℝ :=
  if a=3 then x^2 else (1+x)^(2*(a-1))

theorem mu_mem {a : ℕ} (ha : 3≤a) : mu a ∈ V := by
  have h : (3:ℝ) ≤ a := by exact_mod_cast ha
  have h' : 0 < (a:ℝ) := by linarith
  unfold mu
  split_ifs <;> constructor <;> norm_num1
  · exact sub_pos.mpr ((div_lt_one h').mpr (by linarith))
  · linarith [one_div_pos.mpr h']

theorem I_power (k : ℕ) : I (fun x => (1+x)^k) = (2^(k+1)-1)/((k:ℝ)+1) := by
  have u := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=1)
    (fun x : ℝ => x^k) 1
  rw [I,u,integral_pow]
  norm_num

theorem I_first (k : ℕ) :
    I (fun x => x*(1+x)^k) = (2^(k+2)-1)/((k:ℝ)+2) - (2^(k+1)-1)/((k:ℝ)+1) := by
  have e : (fun x : ℝ => x*(1+x)^k) = fun x => (1+x)^(k+1)-(1+x)^k := by
    funext x
    ring
  rw [e,I_sub (by fun_prop) (by fun_prop),I_power,I_power]
  push_cast
  ring

theorem lowerMean {a : ℕ} (ha : 3≤a) :
    mu a * I (lowerWeight a) ≤ I (fun x => x*lowerWeight a x) := by
  by_cases h : a=3
  · subst a
    have e : (fun x : ℝ => x*lowerWeight 3 x) = fun x => x^3 := by
      funext x
      simp [lowerWeight]; ring
    rw [e,show lowerWeight 3=(fun x => x^2) from by funext x; simp [lowerWeight]]
    unfold I; rw [integral_pow,integral_pow]
    norm_num [mu]
  rw [show lowerWeight a=(fun x => (1+x)^(2*(a-1))) by funext x; simp [lowerWeight,h],
    I_first,I_power]
  by_cases h4 : a=4
  · subst a; norm_num [mu]
  rw [mu,ite_eq_right h,ite_eq_right h4,show 2*(a-1)+2=2*(a-1)+1+1 by omega,
    pow_succ (2:ℝ) (2*(a-1)+1)]
  have e : ((2*(a-1) : ℕ) : ℝ)=2*a-2 := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast; ring
  rw [e]
  have h3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have u : (0:ℝ)<a := by linarith
  rw [show (2:ℝ)*a-2+2=2*a by ring,show (2:ℝ)*a-2+1=2*a-1 by ring]
  have v : (0:ℝ)<2*a-1 := by linarith
  field_simp
  have v2 : (0:ℝ)<(a:ℝ)*2-1 := by linarith
  field_simp
  nlinarith

theorem lowerMoment {a : ℕ} (ha : 3≤a) {F : ℝ → ℝ} (cf : Continuous F)
    (hn : ∀ x ∈ U, 0 ≤ F x) (cmp : Up F (lowerWeight a)) :
    mu a * I F ≤ I (fun x => x*F x) := by
  have ht := mu_mem ha
  apply meanLower cf _ cmp ht (hn _ (V.U ht)) _ (lowerMean ha)
  · unfold lowerWeight
    split_ifs <;> fun_prop
  · have h := ht.1
    unfold lowerWeight
    split_ifs <;> positivity

end
end Peak
