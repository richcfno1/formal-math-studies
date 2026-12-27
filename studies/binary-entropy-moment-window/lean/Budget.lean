import Path

/-! Exact reporting budgets at fixed skew and at free skew. -/
open Set Finset
noncomputable section
namespace Moment
variable {W : Window} {z κ y : ℝ} {f : ℝ → ℝ} {M : Law}

theorem two_needed (h : Fits W M) : 2 ≤ size M := by
  have hex : Nonempty M.I := by
    by_contra! he
    have : IsEmpty M.I := he
    simpa using h.mass
  obtain ⟨i⟩ := hex
  by_contra! hn
  have hs : (univ : Finset M.I).card ≤ 1 := Nat.le_of_lt_succ hn
  have he (j : M.I) : M.x j = M.x i := congrArg M.x
    (card_le_one.mp hs _ (mem_univ j) _ (mem_univ i))
  have hall (g : ℝ → ℝ) : avg M g = g (M.x i) := by
    unfold avg
    simp_rw [he]
    rw [← sum_mul,h.mass,one_mul]
  have h1 := h.one
  have h2 := h.two
  rw [hall] at h1 h2
  simp [h1] at h2
  exact W.pv.ne h2

theorem small_support (h : Fits W M) (hs : size M ≤ 2) :
    ∃ a b, ∀ i, M.x i = a ∨ M.x i = b := by
  have h2 : 1 < (univ : Finset M.I).card := two_needed h
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h2
  refine ⟨M.x i,M.x j,?_⟩
  intro k
  by_cases hik : i = k
  · exact Or.inl (congrArg M.x hik.symm)
  by_cases hjk : j = k
  · exact Or.inr (congrArg M.x hjk.symm)
  exact (not_lt_of_ge hs (two_lt_card.mpr ⟨i,hi,j,hj,k,mem_univ k,hij,hik,hjk⟩)).elim

theorem pair_only (h : Slice W z M) (hs : size M ≤ 2) (f : ℝ → ℝ) :
    avg M f = high W f z := by
  obtain ⟨a,b,hx⟩ := small_support h.toFits hs
  have he (i : M.I) : (M.x i-a)*(M.x i-b)=0 := by
    rcases hx i with e|e <;> simp [e]
  have hz : avg M (fun x => (x-a)*(x-b)) = 0 := sum_eq_zero (fun i _ => by simp [he])
  have hu : avg M (fun x => x*((x-a)*(x-b))) = 0 :=
    sum_eq_zero (fun i _ => by simp [he])
  rw [cubic_eval h (a*b) (-(a+b)) 1 0 (by intro x;ring)] at hz
  rw [cubic_eval h 0 (a*b) (-(a+b)) 1 (by intro x;ring)] at hu
  have he' : z = a+b := by
    apply mul_left_cancel₀ W.pv.ne'
    linarith
  apply top_unique h
  apply sum_eq_zero
  intro i _
  have hr : square W z (M.x i) = 0 := by
    rw [square,he']
    have hh : M.x i ^ 2-(a+b)*M.x i-W.v=0 := by linarith [he i]
    rw [hh]
    norm_num
  rw [hr,mul_zero]

theorem strict_width (hf : Control W f κ) (hz : z ∈ Ioo (left W) (right W)) :
    low W f z < high W f z := by
  have hs := gauss_slice (W := W) (z := z) (Ioo_subset_Icc_self hz)
  apply (slice_bounds hf hs).1.lt_of_ne
  intro he
  have h0 := (bottom_eq hf hs).mp he.symm
  have hd := sub_pos.mpr (pq_order W z)
  obtain ⟨hp,hq⟩ := pq_sign W z
  have hl : p W z = -W.a ∨ p W z = W.b ∨ p W z = mid W z :=
    h0 true (div_pos hq hd)
  have hr : q W z = -W.a ∨ q W z = W.b ∨ q W z = mid W z :=
    h0 false (div_pos (neg_pos.mpr hp) hd)
  have hP : p W z ≠ -W.a := by
    intro h
    have hh := pq_mul W z
    rw [h] at hh
    linarith [strict_pair (W := W) (z := z) (Ioo_subset_Icc_self hz) hz.1.ne']
  have hQ : q W z ≠ W.b := by
    intro h
    have hh := pq_mul W z
    rw [h] at hh
    have h1 := hz.2
    unfold right at h1
    rw [lt_sub_comm,div_lt_iff₀ W.pb] at h1
    nlinarith [congrArg (· * W.b) (pq_add W z)]
  rcases hl with h|h|h
  · exact hP h
  · linarith [W.pb]
  rcases hr with e|e|e
  · linarith [W.pa]
  · exact hQ e
  · linarith

theorem slice_two (hz : z ∈ band W) (f : ℝ → ℝ) (y : ℝ) :
    (∃ M, Slice W z M ∧ size M ≤ 2 ∧ avg M f = y) ↔ y = high W f z := by
  constructor
  · rintro ⟨M,h,hs,rfl⟩
    exact pair_only h hs f
  · intro he
    exact ⟨_,gauss_slice hz,(size_gauss _ _).le,he.symm⟩

def threshold (W : Window) (f : ℝ → ℝ) :=
  min (high W f (left W)) (high W f (right W))

theorem at_threshold (W : Window) (f : ℝ → ℝ) :
    ∃ r ∈ band W, high W f r = threshold W f ∧ low W f r = threshold W f := by
  unfold threshold
  rcases le_total (high W f (left W)) (high W f (right W)) with h|h
  · rw [min_eq_left h]
    exact ⟨_,left_mem_Icc.mpr (separated W).le,rfl,(close_left W f).symm⟩
  · rw [min_eq_right h]
    exact ⟨_,right_mem_Icc.mpr (separated W).le,rfl,(close_right W f).symm⟩

def realizes (W : Window) (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :=
  ∃ M, Fits W M ∧ size M ≤ n ∧ avg M f = y

theorem two_range (hf : Control W f κ) (h : Apex W f z) (y : ℝ) :
    realizes W f 2 y ↔ y ∈ Icc (threshold W f) (high W f z) := by
  constructor
  · rintro ⟨M,hm,hs,rfl⟩
    have hz := slice_of_fit hm
    rw [pair_only hz hs]
    exact ⟨high_chord hf (feasible_band hz),h.best _ (feasible_band hz)⟩
  · intro hy
    obtain ⟨r,hr,he,_⟩ := at_threshold W f
    rw [← he] at hy
    obtain ⟨j,hj,he'⟩ := isPreconnected_Icc.intermediate_value hr h.mem
      (show ContinuousOn (high W f) (band W) from gauss_cont W hf.cont) hy
    exact ⟨_,(gauss_slice hj).toFits,(size_gauss _ _).le,he'⟩

theorem three_range (hf : Control W f κ) {s : ℝ} (h : Apex W f z)
    (hs : FloorAt W f s) (y : ℝ) :
    realizes W f 3 y ↔ y ∈ Icc (low W f s) (high W f z) := by
  constructor
  · rintro ⟨M,hm,_,rfl⟩
    have hz := slice_of_fit hm
    have hr := feasible_band hz
    obtain ⟨hl,hu⟩ := slice_bounds hf hz
    exact ⟨(hs.best _ hr).trans hl,hu.trans (h.best _ hr)⟩
  · intro hy
    rcases le_total (threshold W f) y with he|he
    · obtain ⟨M,hm,hw,hf'⟩ := (two_range hf h y).mpr ⟨he,hy.2⟩
      exact ⟨M,hm,by omega,hf'⟩
    obtain ⟨r,hr,_,he'⟩ := at_threshold W f
    obtain ⟨j,hj,he''⟩ := isPreconnected_Icc.intermediate_value hs.mem hr (low_cont W hf.cont)
      (show y ∈ Set.Icc (low W f s) (low W f r) from ⟨hy.1,he.trans_eq he'.symm⟩)
    exact ⟨_,(lobatto_slice hj).toFits,(size_lobatto _ _).le,he''⟩
end Moment
