import Network

/-! Existence and comparison without irreducibility. -/
open Finset
noncomputable section
namespace Patch
variable {I : Type*}

structure Habitat (I : Type*) where
  a : I → ℝ
  k : I → ℝ
  pa : ∀ i, 0 < a i
  pk : ∀ i, 0 < k i

def growth (H : Habitat I) (x : I → ℝ) (i : I) : ℝ :=
  H.a i * x i * (H.k i - x i)

variable [Fintype I] {H : Habitat I} {w : I → I → ℝ} {x y : I → ℝ}

structure Steady (H : Habitat I) (w : I → I → ℝ) (x : I → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  eqn : ∀ i, growth H x i = outflow w x i

def denom (H : Habitat I) (w : I → I → ℝ) (M : ℝ) (i : I) :=
  (∑ j, w i j) + 2 * H.a i * M

def step (H : Habitat I) (w : I → I → ℝ) (M : ℝ) (x : I → ℝ) (i : I) :=
  ((∑ j, w j i * x j) + H.a i * x i * (H.k i + 2*M - x i)) / denom H w M i

theorem denom_pos (H : Habitat I) (hw : Balanced w) {M : ℝ} (hp : 0 < M) (i : I) :
    0 < denom H w M i :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => hw.nn i j)
    (mul_pos (mul_pos zero_lt_two (H.pa i)) hp)

theorem step_mono (H : Habitat I) (hw : Balanced w) {M : ℝ} (hp : 0 < M)
    (h : ∀ j, x j ≤ y j) (hM : ∀ j, y j ≤ M) (i : I) :
    step H w M x i ≤ step H w M y i := by
  apply div_le_div_of_nonneg_right _ (denom_pos H hw hp i).le
  apply add_le_add (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw.nn j i)))
  have hf : 0 ≤ H.k i + 2*M - y i - x i := by linarith [h i,hM i,H.pk i]
  exact sub_nonneg.mp (by
    convert mul_nonneg (mul_nonneg (H.pa i).le (sub_nonneg.mpr (h i))) hf using 1
    ring)

theorem step_residual (H : Habitat I) (hw : Balanced w) {M : ℝ} (hp : 0 < M)
    (x : I → ℝ) (i : I) :
    (step H w M x i - x i) * denom H w M i = growth H x i - outflow w x i := by
  unfold step
  rw [sub_mul, div_mul_cancel₀ _ (denom_pos H hw hp i).ne']
  simp only [denom, growth, outflow, sum_sub_distrib, ← sum_mul]
  ring

theorem constant_flow (hw : Balanced w) (t : ℝ) (i : I) :
    outflow w (fun _ => t) i = 0 := by
  simp only [outflow,sum_sub_distrib,← sum_mul,hw.bal i,sub_self]

theorem steady_box (H : Habitat I) (hw : Balanced w) {m M : ℝ} (hm : 0 < m)
    (hl : ∀ i, m ≤ H.k i) (hu : ∀ i, H.k i ≤ M) (h : m ≤ M) :
    ∃ x, Steady H w x ∧ ∀ i, x i ∈ Set.Icc m M := by
  have hp := hm.trans_le h
  have : Fact (m ≤ M) := ⟨h⟩
  have bounds (z : I → Set.Icc m M) (i : I) :
      step H w M (fun j => z j) i ∈ Set.Icc m M := by
    constructor
    · apply le_trans _ (step_mono H hw hp (x := fun _ => m) (y := fun j => z j)
        (fun j => (z j).2.1) (fun j => (z j).2.2) i)
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (denom_pos H hw hp i)
      rw [step_residual H hw hp, constant_flow hw, sub_zero]
      exact mul_nonneg (mul_pos (H.pa i) hm).le (sub_nonneg.mpr (hl i))
    · apply le_trans (step_mono H hw hp (x := fun j => z j) (y := fun _ => M)
        (fun j => (z j).2.2) (fun _ => le_rfl) i)
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_left _ (denom_pos H hw hp i)
      rw [step_residual H hw hp, constant_flow hw, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (H.pa i) hp).le (sub_nonpos.mpr (hu i))
  let T : (I → Set.Icc m M) →o (I → Set.Icc m M) :=
    { toFun := fun z i => ⟨_,bounds z i⟩
      monotone' := fun z v hz i => step_mono H hw hp (x := fun j => z j)
        (y := fun j => v j) (fun j => hz j) (fun j => (v j).2.2) i }
  let z := T.lfp
  refine ⟨fun i => z i,⟨fun i => hm.trans_le (z i).2.1,?_⟩,fun i => (z i).2⟩
  intro i
  have hz : step H w M (fun j => z j) i = z i :=
    congrArg Subtype.val (congrFun T.map_lfp i)
  apply sub_eq_zero.mp
  rw [← step_residual H hw hp, hz, sub_self, zero_mul]

theorem steady_exists (H : Habitat I) (hw : Balanced w) : ∃ x, Steady H w x := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨H.k,H.pk,fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨i,_,hi⟩ := exists_min_image univ H.k univ_nonempty
    obtain ⟨j,_,hj⟩ := exists_max_image univ H.k univ_nonempty
    obtain ⟨x,hx,_⟩ := steady_box H hw (H.pk i) (fun k => hi k (mem_univ _))
      (fun k => hj k (mem_univ _)) (hi j (mem_univ _))
    exact ⟨x,hx⟩

theorem comparison (hw : Balanced w) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hs : ∀ i, outflow w x i ≤ growth H x i)
    (ht : ∀ i, growth H y i ≤ outflow w y i) : ∀ i, x i ≤ y i := by
  intro k
  by_contra! hn
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => x j / y j) ⟨k,mem_univ _⟩
  let r := x i / y i
  have hr : 1 < r := ((one_lt_div (hy k)).mpr hn).trans_le (hi k (mem_univ _))
  have rp := zero_lt_one.trans hr
  have b (j : I) : x j ≤ r * y j := (div_le_iff₀ (hy j)).mp (hi j (mem_univ _))
  have he : r * y i = x i := div_mul_cancel₀ _ (hy i).ne'
  have hxy : y i < x i := (one_lt_div (hy i)).mp hr
  have he' : r * outflow w y i ≤ outflow w x i := by
    unfold outflow
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_sub, mul_left_comm r, he, mul_left_comm r]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (b j) (hw.nn j i)) _
  have he'' : growth H x i < r * growth H y i := by
    unfold growth
    rw [← mul_assoc r, mul_left_comm r, he]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hxy _) (mul_pos (H.pa i) (hx i))
  exact he''.not_ge ((mul_le_mul_of_nonneg_left (ht i) rp.le).trans (he'.trans (hs i)))

theorem steady_unique (hw : Balanced w) (hx : Steady H w x) (hy : Steady H w y) :
    x = y := by
  have aux {z v : I → ℝ} (hz : Steady H w z) (hv : Steady H w v) : ∀ i, z i ≤ v i :=
    comparison hw hz.pos hv.pos (fun i => (hz.eqn i).ge) (fun i => (hv.eqn i).le)
  exact funext fun i => (aux hx hy i).antisymm (aux hy hx i)
end Patch
