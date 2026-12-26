import Variation

/-! The exact transition between two layers and three or more. -/
noncomputable section
namespace Layer

def phase (t : ℝ) := 1 - 4*t + 4*t^2 - 4*t^3

def poly (t a b : ℝ) := b^2 - 2*(1-t)*a*b - t*a^2

variable {t a b c : ℝ} {L R : List ℝ} {n : ℕ}

theorem compare_poly (t b c : ℝ) :
    poly t b c - c^2 * phase t =
      (2*t*c-b)*(2*(1-t)*c + t*(2*t*c+b)) := by
  unfold phase poly
  ring

theorem sign_phase (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 < b) (hc : 0 < c) :
    (2*t*c < b ↔ poly t b c < c^2 * phase t) := by
  have h := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht')) hc.le)
    (mul_pos ht (add_pos (mul_pos (mul_pos zero_lt_two ht) hc) hb))
  rw [← sub_neg (a := poly t b c),compare_poly]
  exact ⟨fun hl => mul_neg_of_neg_of_pos (sub_neg.mpr hl) h,
    fun hh => sub_neg.mp (neg_of_mul_neg_left hh h.le)⟩

theorem first_ratio (ht : 0 < t) (ht' : t ≤ 1)
    (h : Best t n (a::b::c::R)) : 2*t*c < b := by
  have ha := local_pair (L := []) h
  have hb := local_pair (L := [a]) h
  have hr := mass_nn (l := R) (by
    have he := h.legal.1
    simp only [Good,List.forall_mem_cons] at he
    exact he.2.2.2)
  by_cases h0 : t ≤ 1/2
  · have hg := gap_bound ha h0 ht
    simp only [cut,List.sum_nil,List.sum_cons] at hg
    linarith [mul_nonneg ht.le hr]
  · have h1 := ordered ha ht'
    have h2 := ordered hb ht'
    have h3 := ha.slack
    simp only [cut,List.sum_nil,List.sum_cons] at h3
    have hs := ha.stat
    simp only [cut,List.sum_nil,List.sum_cons] at hs
    have h4 : (2*t-1)*(b-a)^2 + (1-t)*a^2 + 2*t*(b-a)*(c-b+R.sum) = 0 := by
      linear_combination -hs
    have hp := mul_nonneg (show 0 ≤ 2*t-1 by linarith) (sq_nonneg (b-a))
    have hq := mul_nonneg (mul_nonneg (mul_pos zero_lt_two ht).le (sub_nonneg.mpr h1))
      (add_nonneg (sub_nonneg.mpr h2) hr)
    rcases ht'.eq_or_lt with rfl|hl
    · norm_num at h3
      linarith
    · have h5 := mul_pos (sub_pos.mpr hl) (pow_pos ha.pa 2)
      linarith only [h4,hp,hq,h5]

theorem three_forces (ht : 0 < t) (ht' : t ≤ 1)
    (h : Best t n (a::b::c::R)) : 0 < phase t := by
  have ha := local_pair (L := []) h
  have hb := local_pair (L := [a]) h
  have hr := mass_nn (l := R) (by
    have he := h.legal.1
    simp only [Good,List.forall_mem_cons] at he
    exact he.2.2.2)
  have ht2 := (sign_phase ht ht' hb.pa hb.pb).mp (first_ratio ht ht' h)
  have hg : 0 ≤ poly t b c := by
    unfold poly
    rw [stationary_polynomial hb]
    exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg (by simpa using ha.pa.le)
      (mul_nonneg ht.le hr))) (sub_nonneg.mpr (ordered hb ht'))
  exact pos_of_mul_pos_right (hg.trans_lt ht2) (sq_nonneg _)

theorem phase_bound (ht : 0 < t) (ht' : t ≤ 1) (hp : phase t ≤ 0)
    {l : List ℝ} (h : Best t n l) : l.length ≤ 2 := by
  match l with
  | [] | [_] | [_,_] => simp
  | _::_::_::_ => exact (hp.not_gt (three_forces ht ht' h)).elim

theorem unique_phase : ∃! t, t ∈ Set.Ioo (0:ℝ) 1 ∧ phase t = 0 := by
  have hc : Continuous phase := by unfold phase;fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [phase],by norm_num [phase]⟩)
  have h0 : 0 < t := ht.1.lt_of_ne (by rintro rfl;norm_num [phase] at he)
  have h1 : t < 1 := ht.2.lt_of_ne (by rintro rfl;norm_num [phase] at he)
  refine ⟨t,⟨⟨h0,h1⟩,he⟩,?_⟩
  rintro y ⟨hy,he'⟩
  have h : 0 < 1-t-y+t^2+t*y+y^2 := by
    nlinarith [sq_nonneg (t-1/2),sq_nonneg (y-1/2),mul_pos h0 hy.1]
  have e : (y-t)*(1-t-y+t^2+t*y+y^2) = 0 := by
    unfold phase at he he'
    linear_combination (he-he')/4
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.ne')

theorem needs_two (ht : 0 < t) (hn : 2 ≤ n) {l : List ℝ} (h : Best t n l) :
    2 ≤ l.length := by
  have hf : Feasible [1/2,1/2] := by norm_num [Feasible,Good]
  have hp : 0 < value t l := by
    apply lt_of_lt_of_le _ (h.best _ hf hn)
    norm_num [value,sq]
    linarith
  match l with
  | [] => simp [value] at hp
  | [_] => simp [value,sq] at hp
  | _::_::_ => simp

theorem two_exists (ht : 0 < t) : ∃ a b, Best t 2 [a,b] := by
  obtain ⟨l,h⟩ := best_exists t (n := 2) (by decide)
  have hl := le_antisymm h.size (needs_two ht le_rfl h)
  match l with
  | [] | [_] | _::_::_::_ => simp at hl
  | [a,b] => exact ⟨a,b,h⟩

theorem pair_poly (h : Best t n [a,b]) : poly t a b = 0 := by
  have he := stationary_polynomial (local_pair (L := []) h)
  simpa [cut,poly] using he

theorem split_first (h : Feasible (a :: R)) (ht : 0 ≤ t) (hi : 2*t*R.sum < a) :
    ∃ x y, Feasible (x :: y :: R) ∧ value t (a :: R) < value t (x :: y :: R) := by
  have hr := (List.forall_mem_cons.mp h.1).2
  let x := (a-2*t*R.sum)/2
  have hx : 0 < x := by unfold x;linarith
  have hy : 0 < a-x := by
    unfold x
    linarith [mul_nonneg ht (mass_nn hr)]
  refine ⟨x,a-x,⟨List.forall_mem_cons.mpr ⟨hx,List.forall_mem_cons.mpr ⟨hy,hr⟩⟩,?_⟩,?_⟩
  · simpa [List.sum_cons,← add_assoc] using h.2
  · have e := split_value t [] R x (a-x)
    simp only [List.nil_append,add_sub_cancel,cut,List.sum_nil,zero_add] at e
    rw [e,lt_add_iff_pos_right]
    apply mul_pos (mul_pos hx hy)
    have h1 := mul_nonneg ht hx.le
    unfold x at *
    linarith

def Global (t : ℝ) (l : List ℝ) :=
  Feasible l ∧ ∀ k, Feasible k → value t k ≤ value t l

theorem triple_improves (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 0 < phase t) (h : Best t 2 [a,b]) :
    ∃ x y, Feasible [x,y,b] ∧ value t [a,b] < value t [x,y,b] := by
  have h1 := local_pair (L := []) h
  have hi := (sign_phase ht ht' h1.pa h1.pb).mpr
    (by rw [pair_poly h];exact mul_pos (pow_pos h1.pb 2) hp)
  exact split_first h.legal ht.le (by simpa using hi)

theorem two_transition (ht : 0 < t) (ht' : t ≤ 1) (h : Best t 2 [a,b]) :
    Global t [a,b] ↔ phase t ≤ 0 := by
  constructor
  · intro hg
    by_contra! hp
    obtain ⟨x,y,hk,hlt⟩ := triple_improves ht ht' hp h
    exact hlt.not_ge (hg.2 _ hk)
  · intro hp
    refine ⟨h.legal,?_⟩
    intro k hk
    obtain ⟨l,hl⟩ := best_exists t (n := k.length+1) (by omega)
    exact (hl.best k hk (by omega)).trans (h.best l hl.legal (phase_bound ht ht' hp hl))

theorem optimal_ratio (ht : 0 < t) (ht' : t ≤ 1) (h : Best t 2 [a,b]) :
    b = a * (1-t+Real.sqrt ((1-t)^2+t)) := by
  have hh := local_pair (L := []) h
  have he := pair_poly h
  unfold poly at he
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg (1-t)) ht
  have ha := mul_pos ht hh.pa
  have hv : 0 ≤ b-a*(1-t) := by linarith [ordered hh ht']
  have hu := mul_nonneg hh.pa.le (Real.sqrt_nonneg ((1-t)^2+t))
  have hh' : (b-a*(1-t))^2 = (a * Real.sqrt ((1-t)^2+t))^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le]
    linear_combination he
  have hr := (sq_eq_sq₀ hv hu).mp hh'
  linarith
end Layer
