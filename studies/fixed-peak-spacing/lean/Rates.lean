import Shortest
namespace Peak
noncomputable section

def rate (a : ℕ) : ℝ := if a=2 then 3/4 else 2*mu a/a

variable {a d : ℕ} {L R : List ℕ}

theorem rate_lower (ha : 2 ≤ a) (hl : ∀ c ∈ L, a ≤ c) (hr : ∀ c ∈ R, a ≤ c) :
    rate a * pair L R (K a) ≤ pair L R (K (a+1)) := by
  unfold rate
  split
  · subst a; exact pairTwo L R
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (a:ℝ)]
    exact pairLower (by omega) hl hr

theorem easyRate (ha : 2 ≤ a) (h : a < d) (hd : a=2 ∨ a+2 ≤ d) :
    2/(d:ℝ) < rate a := by
  have e : (a:ℝ)+1 ≤ d := by exact_mod_cast h
  by_cases v : a=2
  · subst a
    rw [rate,ite_eq_left rfl,div_lt_iff₀ (by positivity)]; push_cast at e;linarith
  have p : (a:ℝ)+2 ≤ d := by exact_mod_cast hd.resolve_left v
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity) p) ?_
  rw [rate,ite_eq_right v]
  by_cases r : a=3
  · norm_num [r,mu]
  by_cases s : a=4
  · norm_num [s,mu]
  rw [mu,ite_eq_right r,ite_eq_right s]
  have c : (5:ℝ) ≤ a := by exact_mod_cast (show 5 ≤ a by omega)
  field_simp
  nlinarith

theorem sharpRate (ha : 3 ≤ a) : upperM a / ((a+1:ℕ) : ℝ) < rate a := by
  by_cases r : a=3
  · norm_num [r,rate,mu,upperM]
  by_cases s : a=4
  · norm_num [s,rate,mu,upperM]
  rw [rate,ite_eq_right (by omega),mu,ite_eq_right r,ite_eq_right s,upperM]
  have c : (5:ℝ) ≤ a := by exact_mod_cast (show 5 ≤ a by omega)
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr c)]

theorem rate_upper (ha : 2 ≤ a) (h : a < d) (h' : L ≠ [] ∨ R ≠ [])
    (hl : ∀ c ∈ L, a ≤ c ∧ c ≤ d+1) (hr : ∀ c ∈ R, a ≤ c ∧ c ≤ d+1)
    (hp : 0 < pair L R (K d)) :
    pair L R (K (d+1)) < rate a * pair L R (K d) := by
  have hd : 0 < d := by omega
  by_cases b : a=2 ∨ a+2 ≤ d
  · refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (easyRate ha h b) hp)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (d:ℝ)]
    exact pairUpper (by omega) L R
  have r : 3 ≤ a := by omega
  obtain rfl : d=a+1 := by omega
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (sharpRate r) hp)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((a+1:ℕ) : ℝ)]
  exact pairSharp r h' (fun c hc => ⟨r.trans (hl c hc).1,(hl c hc).2⟩)
    (fun c hc => ⟨r.trans (hr c hc).1,(hr c hc).2⟩)

end
end Peak
