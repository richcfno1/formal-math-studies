import Defect
import Mixtures
/-! Exact reserve provisioning with machine-dependent starting reserves.
The first lower-tail bound controls guaranteed headroom on every machine. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def Safe (a : ι → ℝ) (β : ℕ → ℝ) (R : Rule ι) (t : ℝ) :=
  ∀ h, Feasible β h → ∀ i, t ≤ residual R a h i

theorem singleton_guarantee (a : ι → ℝ) (hb : Profile β) :
    Safe a β (water a) (tail a β 1) := by
  intro h hf i
  simpa [amt] using water_floor a hb hf {i}

theorem singleton_attack (a : ι → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι)
    (R : Rule ι) :
    ∃ H, Ladder β univ [] H ∧ Feasible β H ∧ ∃ i, residual R a H i ≤ tail a β 1 := by
  obtain ⟨H,hL,hw⟩ := adversary R a hb
  obtain ⟨S,hs,ht⟩ := hw 1 hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  exact ⟨_,hL,ladder_feasible hb hL,i,by simpa [amt] using ht⟩

theorem safe_iff (a : ι → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι) (t : ℝ) :
    (∃ R, Safe a β R t) ↔ t ≤ tail a β 1 := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨H,_,hf,i,ht⟩ := singleton_attack a hb hn R
    exact (h H hf i).trans ht
  · exact fun h => ⟨water a,fun H hf i => h.trans (singleton_guarantee a hb H hf i)⟩

theorem mean_safe_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : ι → ℝ)
    (hb : Profile β) (hn : 0 < Fintype.card ι) (t : ℝ) :
    (∃ P : Lottery ι Ω, ∀ h, Feasible β h →
      ∀ i, t ≤ mean P (fun ω => residual (P.R ω) a h i)) ↔ t ≤ tail a β 1 := by
  rw [← safe_iff a hb hn t]
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨average P,fun h hf i => (hp h hf i).trans_eq (average_residual P a h i)⟩
  · rintro ⟨R,hr⟩
    let ω₀ : Ω := Classical.arbitrary Ω
    let P : Lottery ι Ω := ⟨fun ω => if ω = ω₀ then 1 else 0,fun _ => R,
      fun _ => by split <;> simp,by simp⟩
    exact ⟨P,fun h hf i => (hr h hf i).trans_eq (mean_const P (residual R a h i)).symm⟩

theorem capacity_price (a : ι → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι) (t : ℝ) :
    (∃ R, Safe a β R t) ↔ (Fintype.card ι:ℝ)*(t + harmonicCost β (Fintype.card ι) +
      defect a β) ≤ total a := by
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  rw [safe_iff a hb hn,exact_defect a hb hn,← le_div_iff₀' hp]
  constructor <;> intro h <;> linarith only [h]

theorem budget_bound (a : ι → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι)
    {R : Rule ι} (hs : Safe a β R t) :
    (Fintype.card ι:ℝ)*(t + harmonicCost β (Fintype.card ι)) ≤ total a :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (defect_nonneg a β))
    (Nat.cast_nonneg _)).trans ((capacity_price a hb hn _).mp ⟨_,hs⟩)

theorem critical_design (a : ι → ℝ) (hb : Profile β) (hn : Fintype.card ι = n+1)
    (ht : total a = (Fintype.card ι:ℝ)*(t + harmonicCost β (Fintype.card ι))) :
    (∃ R, Safe a β R t) ↔
      ∀ i, t + harmonicCost β (Fintype.card ι) - β n / (Fintype.card ι:ℝ) ≤ a i := by
  have hs : 0 < Fintype.card ι := by omega
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast hs
  have hu : (∃ R, Safe a β R t) ↔ defect a β = 0 := by
    rw [capacity_price a hb hs t,ht,mul_le_mul_iff_right₀ hp]
    constructor
    · exact fun h => le_antisymm (by linarith only [h]) (defect_nonneg a β)
    · exact fun h => by rw [h,add_zero]
  have hc : (n:ℝ) + 1 = Fintype.card ι := by exact_mod_cast hn.symm
  rw [hu,first_cut a hb hn,hc,ht,sub_div,mul_div_cancel_left₀ _ hp.ne']

theorem equal_design (β : ℕ → ℝ) (hb : Profile β) (hn : 0 < Fintype.card ι) (t : ℝ) :
    let a : ι → ℝ := fun _ => t + harmonicCost β (Fintype.card ι)
    total a = (Fintype.card ι:ℝ)*(t + harmonicCost β (Fintype.card ι)) ∧
      ∃ R, Safe a β R t := by
  let a : ι → ℝ := fun _ => t + harmonicCost β (Fintype.card ι)
  have ht : total a = (Fintype.card ι:ℝ)*(t + harmonicCost β (Fintype.card ι)) := by
    simp [a,total,amt,mul_add]
  have he : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  exact ⟨ht,(critical_design a hb he ht).mpr
    (fun _ => sub_le_self _ (div_nonneg (hb.nonneg _) (Nat.cast_nonneg _)))⟩

end Reserve
