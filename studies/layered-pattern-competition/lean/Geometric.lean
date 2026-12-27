import Asymptotic

/-! Truncations of a geometric profile and the endpoint at zero reverse weight. -/
noncomputable section
namespace Layer

theorem scale_profile (t c : ℝ) (l : List ℝ) :
    (l.map (c * ·)).sum = c * l.sum ∧
    sq (l.map (c * ·)) = c^2 * sq l ∧
    value t (l.map (c * ·)) = c^3 * value t l := by
  induction l with
  | nil => simp [sq,value]
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,sq,value,ih.1,ih.2.1,ih.2.2]
    exact ⟨by ring,by ring,by ring⟩

theorem homogeneous_bound (t M : ℝ) (hM : ∀ l, Feasible l → value t l ≤ M)
    (l : List ℝ) (hl : Good l) (hp : 0 < l.sum) :
    value t l ≤ M * l.sum^3 := by
  obtain ⟨hm,_,hv⟩ := scale_profile t l.sum⁻¹ l
  have hf : Feasible (l.map (l.sum⁻¹ * ·)) := by
    refine ⟨?_,hm.trans (inv_mul_cancel₀ hp.ne')⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_pos (inv_pos.mpr hp) (hl x hx)
  have h := hM _ hf
  rwa [hv,inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos hp 3)] at h

/-- Append a layer of mass u times the current total. The quadratic
remainder is constant and the cubic remainder is affine in the mass. -/
theorem geometric_profile (t u q g : ℝ) (hu : 0 < u)
    (hq : q * (u+2) = u) (hg : g * ((1+u)^3-1) = u^2 + t*u*q) (n : ℕ) :
    ∃ l, Good l ∧ l.length = n+1 ∧ l.sum = (1+u)^n ∧
      sq l = q * l.sum^2 + (1-q) ∧
      value t l = g * (l.sum^3-1) + t*(1-q)*(l.sum-1) := by
  induction n with
  | zero => exact ⟨[1],by simp [Good,sq,value]⟩
  | succ n ih =>
    obtain ⟨l,hl,hn,hm,hs,hv⟩ := ih
    have hp : 0 < l.sum := hm.symm ▸ pow_pos (by positivity) n
    refine ⟨l ++ [u*l.sum],?_,by simp [hn],?_,?_,?_⟩
    · exact List.forall_mem_append.mpr ⟨hl,by simpa using mul_pos hu hp⟩
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,hm,pow_succ]
      ring
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,sq_append,sq,hs]
      linear_combination -u*l.sum^2 * hq
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,value_append,value,sq,hs,hv]
      linear_combination -l.sum^3 * hg

theorem geometric_lower (t M : ℝ) (hM : ∀ l, Feasible l → value t l ≤ M)
    (u : ℝ) (hu : 0 < u) :
    (u^2 + t*u*(u/(u+2))) / ((1+u)^3-1) ≤ M := by
  let q := u/(u+2)
  let g := (u^2 + t*u*q) / ((1+u)^3-1)
  have h1 : 1 < 1+u := by linarith
  have hq : q * (u+2) = u := div_mul_cancel₀ _ (by positivity)
  have h3 : 0 < (1+u)^3-1 := sub_pos.mpr (one_lt_pow₀ h1 (by decide))
  have hg : g * ((1+u)^3-1) = u^2 + t*u*q := div_mul_cancel₀ _ h3.ne'
  change g ≤ M
  by_contra! h
  have he := sub_pos.mpr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((|g|+|t*(1-q)|)/(g-M)) h1
  obtain ⟨l,hl,_,hm,_,hv⟩ := geometric_profile t u q g hu hq hg n
  have hx : 1 ≤ l.sum := hm.ge.trans' (one_le_pow₀ h1.le)
  have hp := zero_lt_one.trans_le hx
  rw [← hm,div_lt_iff₀ he] at hn
  have hb := homogeneous_bound t M hM l hl hp
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 2 ≤ 3)) he.le
  have hg' := mul_le_mul_of_nonneg_left hx (abs_nonneg g)
  have ht' := mul_le_mul_of_nonneg_right (neg_le_abs (t*(1-q))) (sub_nonneg.mpr hx)
  linarith only [hb,hv,hd,hg',ht',le_abs_self g,abs_nonneg (t*(1-q)),
    mul_lt_mul_of_pos_right hn hp]

theorem zero_unattained (l : List ℝ) : ¬ Global 0 l := by
  intro h
  cases l with
  | nil => simpa using h.1.2
  | cons a R =>
    have ha := h.1.1 a (by simp)
    obtain ⟨x,y,hk,hv⟩ := split_first h.1 le_rfl (by simpa using ha)
    exact hv.not_ge (h.2 _ hk)

end Layer
