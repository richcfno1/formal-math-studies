import Sampling
import Interpolation
/-! Small exact instances that separate the different equality notions. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def unitLoad (_ : ℕ) : ℝ := 1

theorem unit_profile : Profile unitLoad := ⟨fun _ => zero_le_one,fun _ _ _ => le_rfl⟩

def uneven (i : Bool) : ℝ := if i then 2 else 0

theorem bool_univ : (univ : Finset Bool) = {false,true} := by decide

theorem missing_counts :
    let a := uneven
    let x := fun _ : Bool => (1:ℝ)
    let β := fun _ : ℕ => (0:ℝ)
    total a = total x ∧
    (∀ k < 2, deficit a (height a β k) = deficit x (height a β k)) ∧
    envelope x β 1 < envelope a β 1 := by
  let σ := fun k : ℕ => if k = 0 then 0 else (2:ℝ)
  have he : ∀ k < Fintype.card Bool, height uneven (fun _ => 0) k = σ k := by
    apply (inverse_knots uneven silent_profile σ).mpr
    intro k hk
    rw [Fintype.card_bool] at hk
    rcases show k = 0 ∨ k = 1 by omega with h|h <;> subst k <;>
      norm_num [recover,σ,balance,low,deficit,total,amt,uneven,bool_univ,Fintype.card_bool,
        filter_insert,filter_singleton]
  refine ⟨?_,?_,?_⟩
  · norm_num [total,amt,uneven,Fintype.sum_bool]
  · intro k hk
    rw [he k (by rwa [Fintype.card_bool])]
    unfold σ
    split <;> norm_num [deficit,uneven,Fintype.sum_bool]
  · rw [silent,silent]
    norm_num [deficit,uneven,Fintype.sum_bool]

theorem pair_budget :
    (∃ R, Safe (fun i : Bool => if i then 2 else 1) unitLoad R 0) ∧
    ¬ (∃ R, Safe (fun i : Bool => if i then 5/2 else 1/2) unitLoad R 0) := by
  have h : Fintype.card Bool = 1 + 1 := Fintype.card_bool
  constructor
  · apply (critical_design _ unit_profile h ?_).mpr
    · intro i
      cases i <;> norm_num [harmonicCost,Fintype.card_bool,sum_range_succ,unitLoad]
    · norm_num [total,amt,harmonicCost,Fintype.sum_bool,Fintype.card_bool,sum_range_succ,unitLoad]
  · intro he
    have ht := (critical_design _ unit_profile h (t := 0) (by
      norm_num [total,amt,harmonicCost,Fintype.sum_bool,Fintype.card_bool,sum_range_succ,unitLoad])
      ).mp he false
    norm_num [harmonicCost,Fintype.card_bool,sum_range_succ,unitLoad] at ht

def triple (s : ℝ) : Option Bool → ℝ
  | none => 0
  | some true => 10 + s
  | some false => 10 - s

def trial (s : ℝ) (k : ℕ) :=
  if k = 0 then -1 else if k = 1 then (17-s)/2 else (19+s)/2

theorem triple_all : (univ : Finset (Option Bool)) = {none,some true,some false} := by decide

theorem triple_knots (s : ℝ) (hs : s = 0 ∨ s = 1) :
    ∀ k < Fintype.card (Option Bool), height (triple s) unitLoad k = trial s k := by
  apply (inverse_knots _ unit_profile _).mpr
  intro k hk
  rw [Fintype.card_option,Fintype.card_bool] at hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with h|h|h <;> subst k <;>
    rcases hs with rfl|rfl <;>
      norm_num [recover,trial,balance,low,deficit,total,amt,triple,triple_all,Fintype.card_bool,
        Fintype.card_option,filter_insert,filter_singleton,unitLoad]

theorem worst_machine_tie :
    tail (triple 0) unitLoad 1 = tail (triple 1) unitLoad 1 ∧
    envelope (triple 0) unitLoad 9 < envelope (triple 1) unitLoad 9 := by
  have h : Fintype.card (Option Bool) = 3 := by simp
  have he (s : ℝ) (hs : s = 0 ∨ s = 1) (k : ℕ) (hk : k < 3) :
      height (triple s) unitLoad k = trial s k := triple_knots s hs k (by rwa [h])
  constructor
  · have hk : 1 ≤ Fintype.card (Option Bool) := by omega
    rw [tail_sum _ _ unit_profile hk,tail_sum _ _ unit_profile hk]
    simp [he 0 (Or.inl rfl),he 1 (Or.inr rfl),trial]
  · rw [hinge_sum _ unit_profile,hinge_sum _ unit_profile,h]
    norm_num [sum_range_succ,he 0 (Or.inl rfl),he 1 (Or.inr rfl),trial]

end Reserve
