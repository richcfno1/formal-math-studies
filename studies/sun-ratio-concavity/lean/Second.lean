import First
namespace Sun
noncomputable section

theorem ev_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n)
    (a : Box (E (U x) n) 20) (d : Box (E (U x) (n+1)) 20) :
    Box (E (V x) n) 54 := by
  have t : (10:ℝ) ≤ n := by exact_mod_cast hn
  have h : Box (2*((n:ℝ)+1)/((n+2)*(n+3))) (1/4) :=
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have s := du_bound hx (n+1) (by omega)
  have p := (u_bound hx (n+1) (by omega)).mul a
  have q := (u_bound hx (n+2) (by omega)).mul ((w_bound t (show (1:ℝ) ≤ 4 by norm_num)).mul d)
  rw [product_E,sq]
  exact ((p.add q).add (h.mul (s.mul s))).weaken (by norm_num)

theorem ef_step {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n)
    (a : Box (E (U x) n) 20) (d : Box (E (U x) (n+1)) 20) :
    1 ≤ -E (F x) (n+2) ∧ -E (F x) (n+2) ≤ 9 := by
  have t : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hy := y_box hx
  have hp := forces hy (u_bound hx (n+1) (by omega)) (v_bound hx n hn)
  obtain ⟨hj,_,hl⟩ := JL hy (show (2:ℝ) ≤ n+5 by linarith)
  obtain ⟨hg,hf⟩ := gains t (show (4:ℝ) ≤ 5 by norm_num) (by norm_num)
  have u := (hj.mul hg).mul d
  have v := (hl.mul hf).mul (ev_bound hx n hn a d)
  have hb := (b_box hy).1
  have c : Box (2*B (Y x)/((n:ℝ)+2)) (1/36) := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) hb.1) (by positivity),
      (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [hb.2,t]
  have g : Box (4*(Y x)^3*((n:ℝ)+3)/((n+1)*(n+2))) (1/400) := by
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cube_box hy).1)
      (by positivity)) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    have w := mul_le_mul_of_nonneg_right (cube_box hy).2 (show 0 ≤ (n:ℝ)+3 by positivity)
    nlinarith only [w,t, sq_nonneg ((n:ℝ)-10)]
  have du := du_bound hx (n+1) (by omega)
  have r := c.mul du
  have s := g.mul (dv_bound hx n hn (du_bound hx n hn) du)
  rw [bend hx]
  constructor <;> linarith only [hp.1,hp.2,u.1,u.2,v.1,v.2,r.1,r.2,s.1,s.2]

theorem eu_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) :
    Box (E (U x) n) 20 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hm : n ≤ 11
    · exact (Poly.start hx n hn hm).2.2
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have a := ef_step hx k (by omega) (ih k (by omega) (by omega))
      (ih (k+1) (by omega) (by omega))
    have d := df_bound hx (k+2+1) (by omega)
    have q : Box (-E (F x) (k+2)) 9 := ⟨by linarith only [a.1],a.2⟩
    have r : Box (-D (F x) (k+2+1)) (5/2) := ⟨by linarith only [d.1],d.2⟩
    have w := (v_bound hx (k+2) (by omega)).mul q
    have y := ((u_bound hx (k+2+1) (by omega)).mul r).mul (jump hx (k+2) hn)
    rw [inverse_E hx _ (by omega)]
    exact (w.add y).weaken (by norm_num)

theorem curvature {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 12 ≤ n) :
    1 ≤ -E (F x) n ∧ -E (F x) n ≤ 9 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  exact ef_step hx k (by omega) (eu_bound hx k (by omega)) (eu_bound hx (k+1) (by omega))

end
end Sun
