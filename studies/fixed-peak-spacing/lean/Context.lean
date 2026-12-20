import Ordering
namespace Peak
noncomputable section

abbrev Fn := ℝ → ℝ
abbrev Kernel := ℝ → ℝ → ℝ
def Nice (f : Kernel) := Continuous (Function.uncurry f)
def outer (L : List ℕ) (f : Fn) : ℝ :=
  if L = [] then f 1 else I (fun x => chain L x 1 * f x)

def pair (L R : List ℕ) (f : Kernel) := outer R fun y => outer L fun x => f x y

theorem outer_empty (f : Fn) : outer [] f = f 1 := by simp [outer]
theorem outer_full {L : List ℕ} (h : L ≠ []) (f : Fn) :
    outer L f = I (fun x => chain L x 1 * f x) := by simp [outer,h]

theorem weightCont (L : List ℕ) : Continuous (fun x => chain L x 1) :=
  chain_comp L continuous_id continuous_const

theorem outer_mul (L : List ℕ) (f : Fn) (c : ℝ) :
    outer L (fun x => c * f x)=c * outer L f := by
  unfold outer
  split
  · rfl
  simp_rw [mul_left_comm (chain L _ 1) c,I_mul]

theorem outer_rmul (L : List ℕ) (f : Fn) (c : ℝ) :
    outer L (fun x => f x * c)=outer L f * c := by
  simp_rw [mul_comm _ c,outer_mul]

theorem outer_add (L : List ℕ) {f g : Fn} (cf : Continuous f) (cg : Continuous g) :
    outer L (fun x => f x + g x)=outer L f + outer L g := by
  unfold outer
  split
  · rfl
  simp_rw [mul_add]
  exact I_add ((weightCont L).mul cf) ((weightCont L).mul cg)

theorem outer_mono (L : List ℕ) {f g : Fn} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ U, f x ≤ g x) : outer L f ≤ outer L g := by
  unfold outer
  split
  · exact h 1 (by simp [U])
  apply I_le ((weightCont L).mul cf) ((weightCont L).mul cg)
  exact fun x hx => mul_le_mul_of_nonneg_left (h x (V.U hx)) (chain_nonneg L hx.1.le zero_le_one)

theorem outer_congr (L : List ℕ) {f g : Fn} (h : ∀ x, f x=g x) :
    outer L f = outer L g := by rw [funext h]

theorem Nice.comp {X : Type*} [TopologicalSpace X] {f : Kernel} (h : Nice f)
    {x y : X → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => f (x t) (y t) :=
  (show Continuous (Function.uncurry f) from h).comp (hx.prodMk hy)

theorem outer_cont (L : List ℕ) {f : Kernel} (h : Nice f) :
    Continuous fun y => outer L (fun x => f x y) := by
  by_cases e : L=[]
  · subst L
    simp only [outer_empty]; exact h.comp continuous_const continuous_id
  simp only [outer_full e,I]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  exact (chain_comp L continuous_snd continuous_const).mul (h.comp continuous_snd continuous_fst)

theorem pair_flip (L R : List ℕ) {f : Kernel} (h : Nice f) :
    pair L R f = pair R L (fun y x => f x y) := by
  by_cases l : L=[]
  · subst L; simp [pair,outer_empty]
  by_cases r : R=[]
  · subst R; simp [pair,outer_empty]
  simp only [pair,outer_full l,outer_full r,I]
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [swap (f:= fun y x => chain R y 1 * (chain L x 1 * f x y)) (by
    exact (chain_comp R continuous_fst continuous_const).mul
      ((chain_comp L continuous_snd continuous_const).mul (h.comp continuous_snd continuous_fst)))]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  ring

theorem pair_mul (L R : List ℕ) (f : Kernel) (c : ℝ) :
    pair L R (fun x y => c*f x y) = c*pair L R f := by simp [pair,outer_mul]

theorem pair_add (L R : List ℕ) {f g : Kernel} (hf : Nice f) (hg : Nice g) :
    pair L R (fun x y => f x y+g x y) = pair L R f + pair L R g := by
  unfold pair
  rw [← outer_add R (outer_cont L hf) (outer_cont L hg)]
  exact outer_congr R fun y => outer_add L (hf.comp continuous_id continuous_const)
    (hg.comp continuous_id continuous_const)

theorem pair_mono (L R : List ℕ) {f g : Kernel} (cf : Nice f) (cg : Nice g)
    (h : ∀ x ∈ U, ∀ y ∈ U, f x y ≤ g x y) : pair L R f ≤ pair L R g := by
  exact outer_mono R (outer_cont L cf) (outer_cont L cg) fun y hy =>
    outer_mono L (cf.comp continuous_id continuous_const) (cg.comp continuous_id continuous_const)
      (fun x hx => h x hx y hy)

theorem pair_symm (L R : List ℕ) (d : ℕ) : pair L R (K d) = pair R L (K d) := by
  rw [pair_flip L R (f:=K d) (K_cont d)]
  have eq : (fun y x => K d x y) = K d := by funext y x; exact K_symm d x y
  rw [eq]

theorem span (L R : List ℕ) (d : ℕ) :
    chain (L++d::R) 1 1 = pair L.reverse R (K d) := by
  rw [pair_symm]
  by_cases l : L=[]
  · subst L; simp only [List.nil_append,List.reverse_nil,pair,outer_empty]
    by_cases r : R=[]
    · subst R; rw [chain,outer_empty]
    rw [outer_full r,chain_cons _ r,I]
    apply intervalIntegral.integral_congr
    intro x _; dsimp; rw [K_symm d x 1,mul_comm]
  rw [chain_append l (by simp),pair,outer_full (List.reverse_ne_nil_iff.mpr l),I]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [chain_reverse]
  by_cases r : R=[]
  · subst R; rw [chain,outer_empty,K_symm d x 1]
  rw [outer_full r,chain_cons _ r,I]
  congr 1
  apply intervalIntegral.integral_congr
  intro z _; dsimp; rw [K_symm d z x,mul_comm]

end
end Peak
