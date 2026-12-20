import Lower

noncomputable section
namespace ConeCount
open Finset


open Real

variable {x a n : ℕ} {e : Edge} {l : Chain} {d : ℝ}

def potential (x : ℕ) : ℝ := if x = 0 then 0 else sizeLog x

theorem potential_step {a : ℕ} (ha : 0 < a) (x : ℕ) :
    (a:ℝ)/(x+a) ≤ potential (x+a) - potential x := by
  have u : 0 < (a:ℝ) := by positivity
  by_cases h : x = 0
  · subst x
    simp [potential,ha.ne',sizeLog,u.ne',Real.log_natCast_nonneg]
  have v : 0 < (x:ℝ) := by positivity
  have w : 0 < (x:ℝ)+a := by positivity
  rw [potential,potential,ite_eq_right (by omega),ite_eq_right h,sizeLog,sizeLog,Nat.cast_add]
  have j := one_sub_inv_le_log_of_pos (div_pos w v)
  rw [log_div w.ne' v.ne',inv_div] at j
  have f : (a:ℝ)/(x+a) = 1 - (x:ℝ)/(x+a) := by field_simp; ring
  linarith

theorem potential_bound (h : x ≤ n) : potential x ≤ sizeLog n := by
  unfold potential
  split
  · exact (size_pos _).le
  rename_i u
  unfold sizeLog
  gcongr

def price (d : ℝ) (e : Edge) := d * √((e.1:ℝ)*e.2)

theorem price_step (hd : 0 < d) (a : Valid e) (x : ℕ) :
    price d e ≤ d^4 * (↑(x+e.1 : ℕ) * (e.2:ℝ)) +
      (potential (x+e.1) - potential x) / d^2 := by
  let A := (x:ℝ)+e.1
  let B := (e.2:ℝ)
  have ea := a.1
  have w : 0 < A := by unfold A; positivity
  have u : 0 ≤ B := by unfold B; positivity
  have v := potential_step a.1 x
  rw [Nat.cast_add]
  apply le_trans _ (add_le_add (le_refl _) (div_le_div_of_nonneg_right v (sq_nonneg d)))
  let R := d^4 * (A*B)
  let S := ((e.1:ℝ)/A) / d^2
  have r : 0 ≤ R := by unfold R; positivity
  have t : 0 ≤ S := by unfold S; positivity
  have i : (price d e)^2 = R*S := by
    unfold price R S B
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
  change price d e ≤ R+S
  nlinarith [mul_nonneg r t]

theorem charge (hd : 0 < d) (g : Good l) (x : ℕ) :
    ∑ e ∈ l.toFinset, price d e ≤ d^4 * energy x l +
      (potential (x+width l) - potential x)/d^2 := by
  induction l generalizing x with
  | nil => simp [energy,width]
  | cons e t ih =>
    obtain ⟨a,b,_⟩ := good_cons.mp g
    have j : e ∉ t.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp g.nodup).1
    rw [List.toFinset_cons,sum_insert j,energy,width,← add_assoc,Nat.cast_add,Nat.cast_mul]
    apply (add_le_add (price_step hd a x) (ih b (x+e.1))).trans
    exact le_of_eq (by ring)

theorem total_price (hd : 0 < d) (g : Good l) (a : mass l = n) :
    ∑ e ∈ l.toFinset, price d e ≤ d^4 * (2*n) + sizeLog n / d^2 := by
  have t : (energy 0 l:ℝ) ≤ 2*n := by
    exact_mod_cast (show energy 0 l ≤ 2*n by rw [← a]; exact (comparison g).2)
  apply (charge hd g 0).trans
  simp only [zero_add,show potential 0 = 0 by simp [potential],sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left t (by positivity))
    (div_le_div_of_nonneg_right (potential_bound ((width_le g).trans a.le)) (by positivity))

theorem harmonic (n : ℕ) : ∑ i ∈ Ioc 0 n, (1:ℝ)/i ≤ potential n := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_add]
    have t := potential_step (a := 1) Nat.one_pos n
    norm_num at t ih ⊢
    linarith

end ConeCount
