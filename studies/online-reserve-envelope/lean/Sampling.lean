import Defect
/-! With positive benchmark loads, equality of the total and the
deficits at an original set of knots suffices. Without positivity,
the low counts in the general inverse theorem really are needed. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

theorem count_from_sample (hb : Profile β) (hp : ∀ k < Fintype.card ι, 0 < β k)
    (ht : total a = total x)
    (hd : ∀ k < Fintype.card ι, deficit a (height a β k) = deficit x (height a β k))
    (hk : k < Fintype.card ι) :
    (low x (height a β k)).card ≤ k := by
  let S := low x (height a β k)
  have h₁ := hd k hk
  rw [deficit_eq x (height a β k)] at h₁
  change deficit a (height a β k) = (S.card:ℝ)*height a β k - amt x S at h₁
  by_contra! hn
  have hs : k + 1 ≤ S.card := hn
  rcases (show k+1 ≤ Fintype.card ι from hk).eq_or_lt with e | h
  · have he := top_level a hb e.symm
    have hcard := le_antisymm (card_le_univ S) (e ▸ hs)
    have hv : (S.card:ℝ) = (k:ℝ)+1 := by exact_mod_cast hcard.trans e.symm
    rw [hv,eq_univ_of_card S hcard] at h₁
    unfold total at ht he
    linarith only [h₁,he,ht,hp k hk]
  · have hl := deficit_bound x (height a β (k+1)) S
    have h₂ := hd (k+1) h
    have hm := height_mono a hb h
    have hv : (k:ℝ)+1 ≤ S.card := by exact_mod_cast hs
    linarith only [spacing a hb h,h₁,h₂,hl,hp k hk,
      mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hm)]

theorem sampled_iff (hb : Profile β) (hp : ∀ k < Fintype.card ι, 0 < β k) :
    (∀ t, envelope a β t = envelope x β t) ↔
      total a = total x ∧ ∀ k < Fintype.card ι,
        deficit a (height a β k) = deficit x (height a β k) := by
  rw [identify_reserves hb]
  exact ⟨fun ⟨h,g⟩ => ⟨h,fun k hk => (g k hk).2⟩,
    fun ⟨h,g⟩ => ⟨h,fun k hk => ⟨count_from_sample hb hp h g hk,g k hk⟩⟩⟩

theorem silent_profile : Profile (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem silent (a : ι → ℝ) (t : ℝ) : envelope a (fun _ => 0) t = deficit a t := by
  let R := water a
  have hf : Feasible (fun _ => 0) ([] : List (Job ι)) :=
    ⟨_,Allocation.empty,fun _ => by simp [quota,amt]⟩
  apply le_antisymm _ (universal_upper a silent_profile hf t)
  obtain ⟨H,hL,hu⟩ := adversary R a silent_profile
  have he := ladder_mass hL R a Subset.rfl
  have hv : residual R a H = a := by
    have ha := sum_eq_sum_iff_of_le (s := univ) (fun i _ => residual_bound R a H i)
    have hz : amt (residual R a H) univ = amt a univ := by
      simpa [quota,residual] using he
    exact funext fun i => ha.mp hz i (mem_univ _)
  have hh := witnesses_deficit hu t
  rwa [hv] at hh

end Reserve
