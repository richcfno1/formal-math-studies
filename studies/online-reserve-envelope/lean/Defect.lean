import Passage
/-! An exact nonnegative defect from the harmonic bound. The defect
vanishes precisely when the very first cut can reach every machine. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def harmonicCost (β : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, β j / ((j:ℝ)+1)

def penalty (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) :=
  if k = 0 then 0 else deficit a (height a β k) / ((k:ℝ)*((k:ℝ)+1))

def defect (a : ι → ℝ) (β : ℕ → ℝ) :=
  ∑ k ∈ range (Fintype.card ι), penalty a β k

def perMachine (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) :=
  (tail a β k + quota β k) / k

theorem deficit_nonneg (a : ι → ℝ) (t : ℝ) : 0 ≤ deficit a t :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem deficit_zero (a : ι → ℝ) (t : ℝ) : deficit a t = 0 ↔ ∀ i, t ≤ a i := by
  constructor
  · intro h i
    have hu : max 0 (t-a i) ≤ deficit a t :=
      single_le_sum (fun j _ => le_max_left 0 (t-a j)) (mem_univ i)
    exact sub_nonpos.mp ((le_max_right _ _).trans (hu.trans_eq h))
  · intro h
    exact sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (h i))

theorem penalty_nonneg (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) : 0 ≤ penalty a β k :=
  by
    unfold penalty
    split
    · exact le_rfl
    · exact div_nonneg (deficit_nonneg a _) (by positivity)

theorem defect_nonneg (a : ι → ℝ) (β : ℕ → ℝ) : 0 ≤ defect a β :=
  sum_nonneg fun _ _ => penalty_nonneg a β _

theorem per_step (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) (hp : 0 < k) :
    perMachine a β (k+1) = perMachine a β k + β k / ((k:ℝ)+1) + penalty a β k := by
  have h₀ : (0:ℝ) < k := by exact_mod_cast hp
  have he := height_eq a hb hk
  have hs := tail_step a β hk
  rw [perMachine,perMachine,quota_succ,penalty,ite_eq_right hp.ne']
  push_cast
  field_simp
  linarith only [he,congrArg (fun z => (k:ℝ)*z) hs]

theorem telescope (a : ι → ℝ) (hb : Profile β) (hk : k ≤ Fintype.card ι) (hp : 1 ≤ k) :
    perMachine a β k = tail a β 1 + harmonicCost β k +
      ∑ i ∈ range k, penalty a β i := by
  induction k,hp using Nat.le_induction with
  | base => simp [perMachine,quota,harmonicCost,penalty]
  | succ k hp ih =>
    rw [per_step a hb hk hp,ih (Nat.le_of_succ_le hk),harmonicCost,harmonicCost,
      sum_range_succ,sum_range_succ]
    ring

theorem exact_defect (a : ι → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι) :
    tail a β 1 = total a / Fintype.card ι - harmonicCost β (Fintype.card ι) - defect a β := by
  have h := telescope a hb le_rfl hn
  rw [perMachine,tail_top,sub_add_cancel] at h
  unfold defect
  linarith only [h]

theorem defect_zero (a : ι → ℝ) (hb : Profile β) (hn : Fintype.card ι = n+1) :
    defect a β = 0 ↔ deficit a (height a β n) = 0 := by
  have hs : n < Fintype.card ι := by omega
  constructor
  · intro h
    by_cases hp : n = 0
    · subst n
      have he := height_eq a hb hs
      rw [tail_zero a hb] at he
      simpa [quota] using he
    have hu : penalty a β n ≤ defect a β :=
      single_le_sum (fun j _ => penalty_nonneg a β j) (mem_range.mpr hs)
    have hz := le_antisymm (hu.trans_eq h) (penalty_nonneg a β n)
    have ht : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hp
    rw [penalty,ite_eq_right hp,div_eq_iff (by positivity),zero_mul] at hz
    exact hz
  · intro h
    refine sum_eq_zero fun i hi => ?_
    have hl := height_order a hb (show i ≤ n by have := mem_range.mp hi;omega) hs
    rw [penalty,le_antisymm ((deficit_step a hl).trans_eq h) (deficit_nonneg a _),zero_div,ite_self]

theorem top_level (a : ι → ℝ) (hb : Profile β) (hn : Fintype.card ι = n+1) :
    ((n:ℝ)+1) * height a β n - deficit a (height a β n) = total a - β n := by
  have hs : n < Fintype.card ι := by omega
  have he := height_balance a hb hs
  have ht := tail_top a β
  rw [hn,quota_succ] at ht
  unfold balance at he
  push_cast at he
  linarith only [he,ht]

theorem first_cut (a : ι → ℝ) (hb : Profile β) (hn : Fintype.card ι = n+1) :
    defect a β = 0 ↔ ∀ i, (total a - β n) / ((n:ℝ)+1) ≤ a i := by
  let t := (total a - β n) / ((n:ℝ)+1)
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [defect_zero a hb hn]
  constructor
  · intro h i
    have he := top_level a hb hn
    rw [h,sub_zero] at he
    rw [← he,mul_div_cancel_left₀ _ hp.ne']
    exact (deficit_zero _ _).mp h i
  · intro h
    have hd := (deficit_zero a t).mpr h
    have hs : n < Fintype.card ι := by omega
    have ht := tail_top a β
    rw [hn,quota_succ] at ht
    have hz : low a t = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (mem_low.mp hi).not_ge (h i)
    have he : height a β n = t := by
      apply (level_iff (post_under a hb hs)).mpr
      rw [hz,hd,sub_zero]
      refine ⟨by simp,?_⟩
      unfold t
      rw [mul_div_cancel₀ _ hp.ne']
      linarith only [ht]
    rwa [he]

end Reserve
