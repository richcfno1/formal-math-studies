import Transition

/-! A uniform finite layer budget for every positive coefficient. -/
noncomputable section
namespace Layer
variable {t a b : ℝ} {L R l : List ℝ} {n : ℕ}

theorem neighbors (h : Best t n (L ++ a::b::R)) :
    0 ≤ L.sum ∧ 0 ≤ R.sum ∧ L.sum + a + b + R.sum = 1 := by
  have hg := h.legal.1
  simp only [Good,List.forall_mem_append,List.forall_mem_cons] at hg
  exact ⟨mass_nn hg.1,mass_nn hg.2.2.2,by simpa [add_assoc] using h.legal.2⟩

theorem seed (ht' : t ≤ 1) (h : Best t n (a::b::R)) :
    t/2 ≤ a+b := by
  have h1 := local_pair (L := []) h
  have h2 := h1.slack
  simp only [cut,List.sum_nil] at h2
  have h3 := h.legal.2
  simp only [List.sum_cons] at h3
  have ha := mul_le_of_le_one_left h1.pa.le ht'
  have hb := mul_le_of_le_one_left h1.pb.le ht'
  nlinarith only [h2,h3,ha,hb,congrArg (t * ·) h3]

theorem grows (ht : 0 < t) (ht' : t ≤ 1) (h : Best t n (L ++ a::R)) :
    (3/2:ℝ)^R.length * (L.sum+a) ≤ 1 := by
  induction R generalizing L a with
  | nil => simpa using h.legal.2.le
  | cons b R ih =>
    have hh := ih (L := L ++ [a]) (a := b) (by simpa using h)
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hh
    have p := local_pair h
    have hs := p.slack
    unfold cut at hs
    have hb := ordered p ht'
    have hr := (neighbors h).2.1
    rw [List.length_cons,pow_succ,mul_assoc]
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_nonneg ht.le hr,mul_le_of_le_one_left p.pa.le ht']

theorem support_bound (ht : 0 < t) (ht' : t ≤ 1) (h : Best t n l) (hn : 2 ≤ n) :
    (3/2:ℝ)^(l.length - 2) * (t/2) ≤ 1 := by
  have hlen := needs_two ht hn h
  match l with
  | [] | [_] => simp at hlen
  | a::b::R =>
    have he := grows (L := [a]) (a := b) ht ht' h
    simpa using (le_trans (mul_le_mul_of_nonneg_left
      (show t/2 ≤ [a].sum+b by simpa using seed ht' h)
      (show 0 ≤ (3/2:ℝ)^R.length by positivity)) he)

structure Minimal (t : ℝ) (l : List ℝ) : Prop where
  global_opt : Global t l
  min_length : ∀ k, Feasible k → k.length < l.length → value t k < value t l

theorem finite_search (ht : 0 < t) (ht' : t ≤ 1) {m : ℕ}
    (hm : 2/t < (3/2:ℝ)^m) (hl : Best t (m+2) l) : Minimal t l := by
  refine ⟨⟨hl.legal,?_⟩,hl.short⟩
  intro k hk
  obtain ⟨v,hv⟩ := best_exists t (n := k.length+2) (by omega)
  have he := support_bound ht ht' hv (by omega)
  have hsz : v.length ≤ m+2 := by
    by_contra! hn
    have hh := pow_lt_pow_right₀ (show (1:ℝ) < 3/2 by norm_num)
      (show m < v.length - 2 by omega)
    have hv' := (div_lt_iff₀ ht).mp (hm.trans hh)
    linarith
  exact (hv.best k hk (by omega)).trans (hl.best v hv.legal hsz)

theorem finite_optimum (ht : 0 < t) (ht' : t ≤ 1) : ∃ l, Minimal t l := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2/t) (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨l,hl⟩ := best_exists t (n := m+2) (by omega)
  exact ⟨l,finite_search ht ht' hm hl⟩

theorem budget_free (h : Minimal t l) : Best t (l.length+2) l :=
  ⟨h.global_opt.1,by omega,fun k hk _ => h.global_opt.2 k hk,h.min_length⟩

theorem first_bound (ht : 0 ≤ t) (h : Minimal t (a::R)) : a ≤ 2*t*R.sum := by
  by_contra! hn
  obtain ⟨_,_,hl,hlt⟩ := split_first h.global_opt.1 ht hn
  exact hlt.not_ge (h.global_opt.2 _ hl)
end Layer
