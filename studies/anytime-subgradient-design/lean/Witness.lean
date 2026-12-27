import Excursion

/-! A fixed clipped affine gradient can delay a large excursion. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}
variable {ε : ℝ}

def clip (ε u x : ℝ) := max (-1) (min u (x/ε))

def prize (ε x v : ℝ) := v*x - ε*v^2/2

theorem clip_range (hu : 0 ≤ u) (ε x : ℝ) : -1 ≤ clip ε u x ∧ clip ε u x ≤ u :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_variational (he : 0 < ε) (hu : 0 ≤ u) (x v : ℝ) (hl : -1 ≤ v) (hr : v ≤ u) :
    (v-clip ε u x) * (x-ε*clip ε u x) ≤ 0 := by
  rcases le_total u (x/ε) with h|h
  · rw [clip,min_eq_left h,max_eq_right (by linarith : (-1:ℝ) ≤ u)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
      (sub_nonneg.mpr (by linarith [(le_div_iff₀ he).mp h]))
  rw [clip,min_eq_right h]
  rcases le_total (-1) (x/ε) with h'|h'
  · rw [max_eq_right h',mul_div_cancel₀ _ he.ne',sub_self,mul_zero]
  rw [max_eq_left h']
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
    (sub_nonpos.mpr (by linarith [(div_le_iff₀ he).mp h']))

theorem optimum (he : 0 < ε) (hu : 0 ≤ u) (x v : ℝ) (hl : -1 ≤ v) (hr : v ≤ u) :
    prize ε x v ≤ prize ε x (clip ε u x) := by
  have hp := clip_variational he hu x v hl hr
  unfold prize
  linarith [mul_nonneg he.le (sq_nonneg (v-clip ε u x))]

def huber (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1) : Instance where
  f x := prize ε x (clip ε u x)
  g := clip ε u
  S := Set.univ
  proj := id
  closed := isClosed_univ
  convex := convex_univ
  inside _ := Set.mem_univ _
  variational _ _ _ := by simp
  opt := Set.mem_univ _
  value := by simp [clip,prize,min_eq_right hu]
  minimum x _ := by simpa [prize] using optimum he hu x 0 (by norm_num) hu
  support x y := by
    have h := clip_range hu ε x
    have hp := optimum he hu y (clip ε u x) h.1 h.2
    unfold prize at hp ⊢
    linarith
  bound x := abs_le.mpr ⟨(clip_range hu ε x).1,(clip_range hu ε x).2.trans hu'⟩

theorem quadratic_upper (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1) (x y : ℝ) :
    let P := huber he hu hu'
    P.f y ≤ P.f x + P.g x * (y-x) + (y-x)^2/(2*ε) := by
  have hh := clip_range hu ε y
  let v := clip ε u y
  let w := clip ε u x
  change prize ε y v ≤ prize ε x w + w*(y-x)+(y-x)^2/(2*ε)
  have h₁ : (v-w)*(x-ε*w) ≤ 0 := clip_variational he hu x v hh.1 hh.2
  have h₂ := sq_nonneg ((v-w)*ε-(y-x))
  unfold prize
  field_simp
  linarith [mul_nonpos_of_nonneg_of_nonpos he.le h₁]

theorem tiny (hs : Steps h n) (hd : 0 < r) (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∀ j, 1 ≤ j → j ≤ n → h j = 0 ∨ 2*ε ≤ h j * u := by
  induction n with
  | zero => exact ⟨r/2,by linarith,by linarith,fun j hj hn => by omega⟩
  | succ n ih =>
    rcases (hs (n+1) (by omega) le_rfl).eq_or_lt with h₀|h₀
    · obtain ⟨ε,he,he',hw⟩ := ih (fun j hj hn => hs j hj (by omega))
      refine ⟨ε,he,he',fun j hj hn => ?_⟩
      by_cases heq : j = n+1
      · exact .inl (by rw [heq,h₀])
      exact hw j hj (by omega)
    obtain ⟨ε,he,he',hw⟩ := ih (fun j hj hn => hs j hj (by omega))
    let e := min ε (h (n+1)*u/2)
    have hl : e ≤ ε := min_le_left _ _
    have hr : e ≤ h (n+1)*u/2 := min_le_right _ _
    refine ⟨e,lt_min he (by linarith [mul_pos h₀ hu]),hl.trans_lt he',fun j hj hn => ?_⟩
    by_cases heq : j = n+1
    · exact .inr (by rw [heq]; linarith)
    exact (hw j hj (by omega)).imp_right fun h => by linarith

/-- A prefix maps the small core onto a set containing that core. The
subgradient selection is the same function at every step. -/
theorem preimage (he : 0 < ε) (hu : 0 < u) (hu' : u ≤ 1)
    (hw : ∀ j, 1 ≤ j → j ≤ n → h j = 0 ∨ 2*ε ≤ h j * u) (y : ℝ) (hy : |y| ≤ ε) :
    ∃ a, |a| ≤ ε ∧ run (huber he hu.le hu') h a n = y := by
  induction n generalizing y with
  | zero => exact ⟨y,hy,rfl⟩
  | succ n ih =>
    have hw' := fun j hj (hn : j ≤ n) => hw j hj (by omega)
    rcases hw (n+1) (by omega) le_rfl with h₀|h₀
    · obtain ⟨a,ha,hz⟩ := ih hw' y hy
      refine ⟨a,ha,?_⟩
      rw [run,hz,h₀,zero_mul,sub_zero]
      rfl
    have hh : 0 < h (n+1) := pos_of_mul_pos_left (by linarith : 0 < h (n+1)*u) hu.le
    have hd : 0 < h (n+1)-ε := by linarith [mul_le_of_le_one_right hh.le hu']
    let z := -y * ε / (h (n+1) - ε)
    have hz : |z| ≤ u*ε := by
      unfold z
      rw [abs_div,abs_mul,abs_neg,abs_of_pos he,abs_of_pos hd,div_le_iff₀ hd]
      have hp : |y| ≤ u*(h (n+1)-ε) := by linarith [mul_le_of_le_one_left he.le hu']
      linarith [mul_le_mul_of_nonneg_right hp he.le]
    have hz' := hz.trans (mul_le_of_le_one_left he.le hu')
    have hm : z / ε ≤ u := (div_le_iff₀ he).mpr (le_trans (le_abs_self _) hz)
    have hl : -1 ≤ z / ε := (le_div_iff₀ he).mpr (by linarith [(abs_le.mp hz').1])
    obtain ⟨a,ha,ha'⟩ := ih hw' z hz'
    refine ⟨a,ha,?_⟩
    rw [run,ha']
    change z-h (n+1)*clip ε u z = y
    rw [clip,min_eq_right hm,max_eq_right hl]
    unfold z
    field_simp
    ring

theorem travel (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : Steps h n) (hi : i ≤ n) (a : ℝ) :
    run (huber he hu hu') h a i - u*(work h n-work h i) ≤ run (huber he hu hu') h a n := by
  induction n,hi using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hw := ih (fun j hj hj' => hs j hj (by omega))
    rw [work_succ,run.eq_2]
    let x := run (huber he hu hu') h a n
    change _ ≤ x - h (n+1) * clip ε u x
    linarith [mul_le_mul_of_nonneg_left (clip_range hu ε x).2 (hs (n+1) (by omega) le_rfl)]

def HuberCap (h : ℕ → ℝ) (R : ℝ) (n : ℕ) (r : ℝ) :=
  ∀ ε u : ℝ, ∀ he : 0 < ε, ∀ hu : 0 ≤ u, ∀ hu' : u ≤ 1, ∀ a : ℝ, |a| ≤ R →
    (huber he hu hu').f (run (huber he hu hu') h a n) ≤ r

theorem trial (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : Steps h n)
    (hi : i ≤ n) (ha : |a| ≤ R) (hc : HuberCap h R n r) :
    u * (run (huber he hu hu') h a i - u*(work h n-work h i)) ≤ r+ε/2 := by
  let P := huber he hu hu'
  have h₀ := hc ε u he hu hu' a ha
  have h₁ := optimum he hu (run P h a n) u (by linarith) le_rfl
  change prize ε (run P h a n) u ≤ P.f (run P h a n) at h₁
  unfold prize at h₁
  linarith [mul_le_mul_of_nonneg_left (travel he hu hu' hs hi a) hu,
    mul_le_of_le_one_right he.le (show u^2 ≤ 1 by nlinarith)]

theorem huber_tests (hs : Steps h n) (hR : 0 < R) (hc : HuberCap h R n r) : Tests h R n r := by
  have hr : 0 ≤ r := by
    let P := huber (ε := 1) (u := 1) zero_lt_one zero_le_one le_rfl
    exact (P.minimum _ (Set.mem_univ _)).trans
      (hc 1 1 zero_lt_one zero_le_one le_rfl 0 (by simpa using hR.le))
  constructor
  · intro u hu hu'
    by_contra! hb
    let ε := u * (R - u * work h n) - r
    have he : 0 < ε := sub_pos.mpr hb
    have hw := trial he hu hu' hs (Nat.zero_le n) (le_of_eq (abs_of_pos hR)) hc
    rw [run,show work h 0 = 0 by simp [work],sub_zero] at hw
    unfold ε at hw
    linarith
  intro i hi hn u hu hu'
  by_contra! hb
  have hu₀ : 0 < u := hu.lt_of_ne (by intro e; rw [← e,zero_mul] at hb; linarith)
  let d := u * (h i - u*(work h n-work h i)) - r
  have hd : 0 < d := sub_pos.mpr hb
  obtain ⟨ε,he,he',hw⟩ := tiny hs (lt_min hR (half_pos hd)) hu₀
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp he'
  cases i with
  | zero => omega
  | succ k =>
    obtain ⟨a,ha,ha'⟩ := preimage he hu₀ hu' (n := k) (h := h)
      (fun j hj hj' => hw j hj (by omega)) (-ε) (by simp [abs_of_pos he])
    have ht := trial he hu₀.le hu' hs hn (ha.trans h₀.le) hc
    rw [run,ha'] at ht
    change u * (-ε-h (k+1)*clip ε u (-ε)-u*(work h n-work h (k+1))) ≤ r+ε/2 at ht
    rw [clip,neg_div,div_self he.ne',min_eq_right (by linarith : (-1:ℝ) ≤ u),max_self] at ht
    unfold d at h₁
    linarith [mul_le_of_le_one_left he.le hu']

theorem reduction (hs : Steps h n) (hR : 0 < R) : Cap h R n r ↔ HuberCap h R n r := by
  constructor
  · intro hc ε u he hu hu' a ha
    exact hc (huber he hu hu') a (Set.mem_univ _) ha
  exact fun hh => upper hs (huber_tests hs hR hh)

theorem necessity (hs : Steps h n) (hR : 0 < R) (hc : Cap h R n r) : Tests h R n r :=
  huber_tests hs hR ((reduction hs hR).mp hc)

theorem exact_cap (hs : Steps h n) (hR : 0 < R) : Cap h R n r ↔ Tests h R n r :=
  ⟨necessity hs hR,upper hs⟩

end Last
