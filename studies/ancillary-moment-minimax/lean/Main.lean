import Phase

/-!
The first two moments may suffice for exact minimax performance even though the law
itself is unknown. The maximal possible sample size and one calibrated root decide this.
-/

noncomputable section
namespace Ancillary

variable {J : Type} [Fintype J] {M : J → ℕ} {p : Fin 3 → ℝ} {a R : ℝ}

def Acceptable (M : J → ℕ) (a : ℝ) : Prop :=
  ∀ j, M j ≤ 5 ∨ M j = 6 ∧ a ≤ 1 + cutoff

theorem threshold_iff (hp : ∀ i, 0 < p i) (hm : ∀ j, 4 ≤ M j)
    (ha : 0 < a) (b : Balance nodes p a R) :
    Optimal nodes M p (rows M) R ↔ Acceptable M a := by
  obtain ⟨h,g⟩ := calibration_range hp ha b
  have ht : 0 ≤ a-1 := by linarith
  rw [optimal_iff hp ha b (fun j => lt_of_lt_of_le (by decide) (hm j))]
  unfold Acceptable
  refine forall_congr' fun j => ?_
  change Feasible (M j) (mix (lag _) _) (mix (lag _) _) ↔ _
  have u := scaled_first (M j) ht
  have v := scaled_second (M j) ht
  rw [sub_add_cancel] at u v
  rw [u,v]
  have f := passes_classified (hm j) ht (by linarith)
  exact f.trans (or_congr_right <| and_congr_right fun _ => by constructor <;> intro <;> linarith)

theorem moment_game (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hm : ∀ j, 4 ≤ M j)
    (ha : 0 < a) (b : Balance nodes p a R) :
    Disclosed nodes M p (rows M) R ∧
    (∀ X, Disclosed nodes M p (rows M) X → R ≤ X) ∧
    ∃ L, Optimal nodes M p (rows M) L ∧ R ≤ L ∧
      (L = R ↔ Acceptable M a) ∧ (R < L ↔ ¬ Acceptable M a) := by
  obtain ⟨u,v⟩ := moments_disclosed hp hs hm ha b
  obtain ⟨L,t⟩ := optimum_exists nodes M hp hs (A := rows M) (fun j => lag_sum _)
  have g := value_lower hp ha b t.1
  have e : L = R ↔ Acceptable M a := by
    rw [← threshold_iff hp hm ha b]
    exact ⟨fun e => e ▸ t,fun h => le_antisymm (t.2 R h.1) g⟩
  exact ⟨u,v,L,t,g,e,by rw [← e]; exact ⟨fun h => h.ne',fun h => g.lt_of_ne (Ne.symm h)⟩⟩

theorem dichotomy (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hm : ∀ j, 4 ≤ M j) :
    ∃ a R L, 0 < a ∧ Balance nodes p a R ∧ Disclosed nodes M p (rows M) R ∧
      (∀ X, Disclosed nodes M p (rows M) X → R ≤ X) ∧
      Optimal nodes M p (rows M) L ∧ R ≤ L ∧
      (L = R ↔ Acceptable M a) ∧ (R < L ↔ ¬ Acceptable M a) := by
  obtain ⟨a,R,ha,b⟩ := calibration node_pos (fun i => (hp i).le) hs
  obtain ⟨u,v,L,t⟩ := moment_game hp hs hm ha b
  exact ⟨a,R,L,ha,b,u,v,t⟩

theorem test_tuning (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance nodes p a R) :
    a ≤ 1 + cutoff ↔ 0 ≤ tiltGap nodes p (1 + cutoff) := by
  have z : tiltGap nodes p a = 0 := by rw [gap_eq,b.1,b.2,sub_self]
  constructor
  · intro h
    rcases h.eq_or_lt with e|e
    · rw [← e,z]
    · exact z.ge.trans (gap_mono node_pos hp ha.le e).le
  · intro h
    by_contra! e
    have u : 0 ≤ 1 + cutoff := by linarith [cutoff_spec.1]
    linarith [gap_mono node_pos hp u e]

theorem centre_shortfall {n : ℕ} (h : 4 ≤ n) {a : ℝ} (g : 1 ≤ a) :
    mix (lag n) (fun i => centre (nodes i) a) < centre n a := by
  let t := a-1
  have ht : 0 ≤ t := sub_nonneg.mpr g
  have e : t+1 = a := sub_add_cancel _ _
  rw [← e,scaled_first _ ht,centre]
  have x : (4 : ℝ) ≤ n := by exact_mod_cast h
  rw [div_lt_div_iff₀ (denom_pos ht) (by positivity)]
  have d : (n : ℝ)*denom t - first n t * ((n : ℝ)+(t+1))^2 =
      ((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*
        ((2+18*t+12*t^2+2*t^3)*n + (26+18*t+3*t^2)*(t+1)^2) := by
    unfold first denom
    ring
  apply sub_pos.mp
  rw [d]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)

theorem forced_improvement (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance nodes p a R)
    (hm : ∀ j, 4 ≤ M j) {d : Fin 3 → ℕ → ℝ} {e : J → ℕ → ℝ}
    (h : Controls nodes M p (rows M) d e R) (j : J) :
    risk (M j) (e j) 0 < risk (M j) (shrink (M j) a) 0 := by
  have u := ((controls_iff hp ha b).mp h).2 j 0 (by norm_num) (by norm_num)
  rw [shrink_risk _ ha]
  norm_num [cap] at u ⊢
  exact u.trans_lt (centre_shortfall (hm j) (calibration_range hp ha b).1.le)

def extras (j : Fin 3) : ℕ := j.val+4

def lowWeights : Fin 3 → ℝ := ![9225/15596,484/15596,5887/15596]

def highWeights : Fin 3 → ℝ := ![648/2120,1183/2120,289/2120]

theorem extras_min (j : Fin 3) : 4 ≤ extras j := by unfold extras; omega

theorem six_success :
    (∀ i, 0 < lowWeights i) ∧ (∑ i, lowWeights i = 1) ∧
    Balance nodes lowWeights (8/7) (3136/15596) ∧
    Optimal nodes extras lowWeights (rows extras) (3136/15596) := by
  have h : ∀ i, 0 < lowWeights i := by intro i; fin_cases i <;> norm_num [lowWeights]
  have b : Balance nodes lowWeights (8/7) (3136/15596) := by
    norm_num [Balance,three,centre,edge,nodes,lowWeights]
  refine ⟨h,by norm_num [lowWeights,Fin.sum_univ_succ],b,?_⟩
  apply (threshold_iff h extras_min (by norm_num) b).mpr
  intro j
  by_cases u : extras j ≤ 5
  · exact Or.inl u
  · exact Or.inr ⟨by unfold extras at *; omega,by linarith [cutoff_bounds.1]⟩

theorem six_gap :
    (∀ i, 0 < highWeights i) ∧ (∑ i, highWeights i = 1) ∧
    Balance nodes highWeights (5/4) (10/53) ∧
    Disclosed nodes extras highWeights (rows extras) (10/53) ∧
    ∃ L, Optimal nodes extras highWeights (rows extras) L ∧ 10/53 < L := by
  have h : ∀ i, 0 < highWeights i := by intro i; fin_cases i <;> norm_num [highWeights]
  have g : ∑ i, highWeights i = 1 := by norm_num [highWeights,Fin.sum_univ_succ]
  have b : Balance nodes highWeights (5/4) (10/53) := by
    norm_num [Balance,three,centre,edge,nodes,highWeights]
  obtain ⟨d,_,L,t,_,_,z⟩ := moment_game h g extras_min (by norm_num) b
  refine ⟨h,g,b,d,L,t,z.mpr ?_⟩
  intro f
  have a := f 2
  norm_num [extras] at a
  linarith [cutoff_bounds.2]

theorem positive_failed_caps :
    0 < P nodes (rows extras) (5/4) 2 ∧
    0 < Q nodes (rows extras) (5/4) 2 ∧
    12 * P nodes (rows extras) (5/4) 2 + Q nodes (rows extras) (5/4) 2 < 12/(6+12) := by
  norm_num [P,Q,rows,three,lag,extras,nodes,centre,edge]

end Ancillary
