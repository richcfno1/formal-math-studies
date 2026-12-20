import Bounds
namespace Sun
noncomputable section

theorem v_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) : Box (V x n) (5/4*(5/4)) :=
  (u_bound hx n hn).mul (u_bound hx (n+1) (by omega))

theorem w_bound {t a : ℝ} (ht : 10 ≤ t) (ha : 1 ≤ a) : Box ((t+1)/(t+a)) 1 := by
  have p : 0 < t+a := by linarith
  have q : 0 < t+1 := by linarith
  exact ⟨by positivity,(div_le_one p).mpr (by linarith)⟩

theorem dv_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n)
    (a : Box (D (U x) n) 4) (b : Box (D (U x) (n+1)) 4) :
    Box (D (V x) n) 10 := by
  have t : (10:ℝ) ≤ n := by exact_mod_cast hn
  rw [product_D]
  exact ((u_bound hx (n+1) (by omega)).mul
    (a.add ((w_bound t (show (1:ℝ) ≤ 3 by norm_num)).mul b))).weaken (by norm_num)

theorem df_step {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n)
    (a : Box (D (U x) n) 4) (d : Box (D (U x) (n+1)) 4) :
    4/5 ≤ -D (F x) (n+2) ∧ -D (F x) (n+2) ≤ 5/2 := by
  have t : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hy := y_box hx
  have hp := forces hy (u_bound hx (n+1) (by omega)) (v_bound hx n hn)
  obtain ⟨hj,_,hl⟩ := JL hy (show (2:ℝ) ≤ n+4 by linarith)
  have hg : Box (gain n 4) (6/5) := by
    unfold gain
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hf := (gains t (show (4:ℝ) ≤ 4 by norm_num) (by norm_num)).2
  have u := (hj.mul hg).mul d
  have v := (hl.mul hf).mul (dv_bound hx n hn a d)
  rw [drift hx]
  constructor <;> linarith only [hp.1,hp.2,u.1,u.2,v.1,v.2]

theorem du_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) : Box (D (U x) n) 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hm : n ≤ 11
    · exact (Poly.start hx n hn hm).2.1
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have a := df_step hx k (by omega) (ih k (by omega) (by omega))
      (ih (k+1) (by omega) (by omega))
    have q : Box (-D (F x) (k+2)) (5/2) := ⟨by linarith only [a.1],a.2⟩
    rw [inverse_D hx _ (by omega)]
    exact ((v_bound hx (k+2) (by omega)).mul q).weaken (by norm_num)

theorem df_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 12 ≤ n) :
    4/5 ≤ -D (F x) n ∧ -D (F x) n ≤ 5/2 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  exact df_step hx k (by omega) (du_bound hx k (by omega)) (du_bound hx (k+1) (by omega))

theorem jump {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) :
    Box (((n:ℝ)+1)*(U x n-U x (n+2))) 1 := by
  have t : (10:ℝ) ≤ n := by exact_mod_cast hn
  have a := du_bound hx n hn
  have d := du_bound hx (n+1) (by omega)
  have h : ((n:ℝ)+1)*(U x n-U x (n+2)) =
      1/((n:ℝ)+2) * (D (U x) n + ((n:ℝ)+1)/(n+3)*D (U x) (n+1)) := by
    unfold D
    push_cast
    field_simp
    ring
  have e : Box (1/((n:ℝ)+2)) (1/12) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  rw [h]
  exact (e.mul (a.add ((w_bound t (show (1:ℝ) ≤ 3 by norm_num)).mul d))).weaken (by norm_num)
end
end Sun
