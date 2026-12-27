import Profile

/-!
The exact quadratic gain when an error budget can be allocated over time.
A capacity list reuses each request's radius field as a nonnegative weight.
An amplitude q yields radius w|q| and quadratic expenditure w q².
-/

namespace Prox
noncomputable section

def scale (u : Request) (q : ℝ) : Request :=
  ⟨u.a, u.radius * |q|, u.pos, mul_nonneg u.nn (abs_nonneg _)⟩

def allocate : List Request → List ℝ → List Request
  | u :: A, q :: Q => scale u q :: allocate A Q
  | _, _ => []

def spend : List Request → List ℝ → ℝ
  | u :: A, q :: Q => u.radius * q ^ 2 + spend A Q
  | _, _ => 0

def mass (A : List Request) := (A.map Request.radius).sum

def Suffixes (A : List Request) (C : ℝ) :=
  ∀ U V, A = U ++ V → mass V ≤ C * duration V

def Gain (A : List Request) (C : ℝ) :=
  ∀ Q : List ℝ, Q.length = A.length → Uniform (allocate A Q) (C * spend A Q / 4)

theorem allocate_length {A : List Request} {Q : List ℝ} (h : Q.length = A.length) :
    (allocate A Q).length = A.length := by
  induction A generalizing Q with
  | nil => simp [allocate]
  | cons u A ih =>
    cases Q with
    | nil => simp at h
    | cons q Q => simp [allocate, ih (Q := Q) (by simpa using h)]

theorem weighted_score {C : ℝ} {A : List Request} {Q Z : List ℝ} {b : ℝ}
    (hs : Suffixes A C) (hq : Q.length = A.length) (hz : Z.length = A.length)
    (hb : 0 ≤ b) (ho : Ordered b Z) :
    C * score (allocate A Q) Z ≤
      C ^ 2 * spend A Q / 4 + (mass A - C * duration A) * b ^ 2 := by
  induction A generalizing Q Z b with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hq hz
    subst Q Z
    simp [score, allocate, spend, mass, duration]
  | cons u A ih =>
    cases Q with
    | nil => simp at hq
    | cons q Q =>
      cases Z with
      | nil => simp at hz
      | cons z Z =>
        rw [Ordered] at ho
        have ht : Suffixes A C :=
          fun U V he => hs (u :: U) V (by rw [he]; rfl)
        have hu := ih (Q := Q) ht (by simpa using hq) (by simpa using hz)
          (hb.trans ho.1) ho.2
        have hsum := hs [] (u :: A) rfl
        have hd := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hb ho.1 2)
          (sub_nonpos.mpr hsum)
        have hsq := mul_nonneg u.nn (sq_nonneg (C * |q| - 2 * z))
        rw [sub_sq, mul_pow, sq_abs] at hsq
        simp only [score, allocate, scale, spend, mass, duration,
          List.map_cons, List.sum_cons] at hu hd ⊢
        linarith only [hsq, hu, hd]

theorem suffix_gain {A : List Request} {C : ℝ} (hc : 0 < C) (hs : Suffixes A C) :
    Gain A C := by
  intro Q hq
  rw [dual_iff]
  intro Z hz
  have h := weighted_score hs hq (hz.1.trans (allocate_length hq)) le_rfl hz.2
  apply le_of_mul_le_mul_left _ hc
  linarith only [h]

/-- A single test switch after U selects exactly the tail V. -/
theorem switch_test (U V : List Request) (C : ℝ) :
    let Q := List.replicate U.length (0 : ℝ) ++ List.replicate V.length 2
    let Z := List.replicate U.length (0 : ℝ) ++ List.replicate V.length C
    spend (U ++ V) Q = 4 * mass V ∧
    score (allocate (U ++ V) Q) Z = 2 * C * mass V - C ^ 2 * duration V := by
  induction U with
  | nil =>
    induction V with
    | nil => simp [score, spend, allocate, duration, mass]
    | cons u V ih =>
      simp only [List.nil_append, List.length_nil, List.replicate_zero,
        List.length_cons, List.replicate_succ, spend, allocate, score, scale, mass,
        duration, List.map_cons, List.sum_cons, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ih ⊢
      constructor <;> linarith
  | cons u U ih =>
    simpa [List.replicate_succ, allocate, score, spend] using ih

theorem ordered_switch (n m : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    Ordered 0 (List.replicate n 0 ++ List.replicate m C) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    suffices ∀ b : ℝ, b ≤ C → Ordered b (List.replicate m C) from this 0 hc
    induction m with
    | zero => exact fun _ _ => trivial
    | succ m ih =>
      intro b hb
      rw [List.replicate_succ]
      exact ⟨hb, ih _ le_rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨le_rfl, ih⟩

/-- The worst-case gain is the maximum suffix capacity per unit time. -/
theorem gain_iff (A : List Request) (C : ℝ) (hc : 0 < C) :
    Gain A C ↔ Suffixes A C := by
  refine ⟨?_, suffix_gain hc⟩
  intro hg U V he
  subst A
  let Q := List.replicate U.length (0 : ℝ) ++ List.replicate V.length 2
  let Z := List.replicate U.length (0 : ℝ) ++ List.replicate V.length C
  have hq : Q.length = (U ++ V).length := by simp [Q]
  have hz : Feasible (allocate (U ++ V) Q) Z :=
    ⟨by rw [allocate_length hq]; simp [Z], ordered_switch _ _ hc.le⟩
  have ht := (dual_iff _ _).mp (hg Q hq) Z hz
  obtain ⟨hs, hv⟩ := switch_test U V C
  unfold Q Z at ht
  rw [hs, hv] at ht
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem heaviest_suffix (A : List Request) (h : 0 < mass A) :
    ∃ U V C, A = U ++ V ∧ 0 < C ∧ 0 < mass V ∧ mass V = C * duration V ∧
      Suffixes A C := by
  let ratio := fun n => mass (A.drop n) / duration (A.drop n)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.Icc 0 A.length) ratio
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  have ha : A ≠ [] := by intro he; simp [he, mass] at h
  have hp : 0 < ratio k := by
    apply lt_of_lt_of_le _ (hk 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩))
    simpa only [ratio, List.drop_zero] using div_pos h (duration_pos ha)
  have hd : A.drop k ≠ [] := by intro he; simp only [ratio, he] at hp; simp [mass] at hp
  have he : mass (A.drop k) = ratio k * duration (A.drop k) :=
    (div_mul_cancel₀ _ (duration_pos hd).ne').symm
  refine ⟨A.take k, A.drop k, ratio k, (A.take_append_drop k).symm, hp,
    he.trans_gt (mul_pos hp (duration_pos hd)), he, ?_⟩
  intro U V hv
  by_cases hz : V = []
  · simp [hz, mass, duration]
  have hi := hk U.length
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [hv, List.length_append]; omega⟩)
  have hj : A.drop U.length = V := by rw [hv, List.drop_left]
  unfold ratio at hi
  rw [hj] at hi
  exact (div_le_iff₀ (duration_pos hz)).mp hi

/-- At the largest suffix ratio, spending only on a maximizing suffix
attains the gain with strictly positive expenditure. -/
theorem energy_frontier (A : List Request) (h : 0 < mass A) :
    ∃ U V C, A = U ++ V ∧ 0 < C ∧ mass V = C * duration V ∧ Gain A C ∧
      let Q := List.replicate U.length (0 : ℝ) ++ List.replicate V.length 2
      0 < spend A Q ∧ Attains (allocate A Q) (C * spend A Q / 4) := by
  obtain ⟨U, V, C, rfl, hc, hv, he, hs⟩ := heaviest_suffix A h
  have hg := suffix_gain hc hs
  refine ⟨U, V, C, rfl, hc, he, hg, ?_⟩
  let Q := List.replicate U.length (0 : ℝ) ++ List.replicate V.length 2
  let Z := List.replicate U.length (0 : ℝ) ++ List.replicate V.length C
  have hq : Q.length = (U ++ V).length := by simp [Q]
  have hz : Feasible (allocate (U ++ V) Q) Z :=
    ⟨by rw [allocate_length hq]; simp [Z], ordered_switch _ _ hc.le⟩
  obtain ⟨hsq, hsz⟩ := switch_test U V C
  refine ⟨by rw [hsq]; positivity, ?_⟩
  obtain ⟨Y, _, hy, _, hm⟩ := exact_profile (allocate (U ++ V) Q)
  have hlo := (hm Z hz).1
  have hhi := hg Q hq _ hy
  have heq : C * spend (U ++ V) Q / 4 = score (allocate (U ++ V) Q) Y := by
    refine le_antisymm ?_ hhi
    apply le_trans _ hlo
    unfold Q Z
    rw [hsq, hsz, he]
    exact le_of_eq (by ring)
  change Attains _ (C * spend (U ++ V) Q / 4)
  rw [heq]
  exact hy

/-- The same multiset of perturbations can have different worst values. -/
theorem order_effect (C : ℝ) :
    (Uniform [⟨1, 3, by norm_num, by norm_num⟩, ⟨1, 1, by norm_num, by norm_num⟩] C ↔ 2 ≤ C) ∧
    (Uniform [⟨1, 1, by norm_num, by norm_num⟩, ⟨1, 3, by norm_num, by norm_num⟩] C ↔
      5 / 2 ≤ C) := by
  let S : List Step :=
    [⟨1, 3 / 2, 1, by norm_num, by norm_num, by norm_num⟩,
     ⟨1, 1 / 2, 1, by norm_num, by norm_num, by norm_num⟩]
  let T : List Step :=
    [⟨1, 1, 1 / 2, by norm_num, by norm_num, by norm_num⟩,
     ⟨1, 1, 3 / 2, by norm_num, by norm_num, by norm_num⟩]
  have hS := calibrated_sharp (S := S) (by norm_num [S, Fits]) C
  have hT := calibrated_sharp (S := T) (by norm_num [T, Fits]) C
  norm_num [S, T, request, cost] at hS hT ⊢
  exact ⟨hS, hT⟩

end
end Prox
