import Ladder
/-! The adversary deletes a highest residual, preserving a total reserve
upper bound. No machine permutations are needed in the induction. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

variable {j : Job ι} {h H : List (Job ι)}

/-- Removed machines began with at least the largest remaining residual. -/
def Sealed (a x : ι → ℝ) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∉ S, x i ≤ a j

theorem active_bound (hs : Sealed a x S) (hi : i ∈ S) (hmax : ∀ j ∈ S, x j ≤ x i)
    (hx : ∀ j, x j ≤ a j) :
    amt x S ≤ (S.card:ℝ)*x i - deficit a (x i) := by
  have hu : deficit a (x i) ≤ ∑ j ∈ S, (x i - x j) := by
    rw [deficit,← sum_subset (subset_univ S)
      (fun j _ hj => max_eq_left (sub_nonpos.mpr (hs i hi j hj)))]
    exact sum_le_sum fun j hj => max_le (sub_nonneg.mpr (hmax j hj))
      (sub_le_sub_left (hx j) _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hu
  unfold amt
  linarith only [hu]

theorem delete_bound (hb : Profile β) (hs : Sealed a x S) (hi : i ∈ S)
    (hmax : ∀ j ∈ S, x j ≤ x i) (hx : ∀ j, x j ≤ a j) (hc : S.card = k+1)
    (ht : amt x S ≤ tail a β (k+1) + quota β k) :
    amt x (S.erase i) ≤ tail a β k + quota β k := by
  have hk : k < Fintype.card ι := by have := card_le_univ S; omega
  rcases le_total (height a β k) (x i) with hu | hu
  · rw [tail_step _ _ hk]
    rw [amt_erase _ hi] at ht
    linarith only [hu,ht]
  · have he := active_bound hs hi hmax hx
    rw [amt_erase _ hi,hc] at he
    push_cast at he
    linarith only [he,smaller_height a hb hk hu]

omit [Fintype ι] in
theorem sealed_delete (hs : Sealed a x S) (hmax : ∀ j ∈ S, x j ≤ x i)
    (hx : x i ≤ a i) : Sealed a x (S.erase i) := by
  intro j hj l hl
  have hj' := mem_of_mem_erase hj
  by_cases h : l = i
  · subst l
    exact (hmax j hj').trans hx
  · exact hs j hj' l (fun hi' => hl (mem_erase.mpr ⟨h,hi'⟩))

/-- Every smaller tail has a witness in one common continuation. -/
theorem adversary_from (R : Rule ι) (a : ι → ℝ) (hb : Profile β)
    (hs : Sealed a (residual R a h) S)
    (ht : amt (residual R a h) S ≤ tail a β S.card + quota β S.card) :
    ∃ H, Ladder β S h H ∧ ∀ k ≤ S.card, ∃ T : Finset ι,
      T ⊆ S ∧ T.card = k ∧ amt (residual R a H) T ≤ tail a β k := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | ne
    · subst S
      refine ⟨h,.stop h,fun k hk => ⟨∅,Subset.rfl,?_,?_⟩⟩
      · simp_all
      · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
        simp [hk0,tail_zero a hb,amt]
    let k := S.card - 1
    have hc : S.card = k+1 := (Nat.sub_add_cancel (card_pos.mpr ne)).symm
    let j : Job ι := ⟨S,β k,ne,hb.nonneg k⟩
    let y := residual R a (j :: h)
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image y ne
    have hs' : Sealed a y S := fun l hl u hu =>
      (residual_step R a h j l).trans (hs l hl u hu)
    have hz : amt y S ≤ tail a β (k+1) + quota β k := by
      rw [hc,quota_succ] at ht
      unfold y
      rw [step_amt R a _ (show j.E ⊆ S from Subset.rfl)]
      change amt (residual R a h) S - β k ≤ _
      linarith only [ht]
    have hdel := delete_bound hb hs' hi hmax (residual_bound R a _ ) hc hz
    rw [← show (S.erase i).card = k from card_erase_of_mem hi] at hdel
    obtain ⟨H,hL,hu⟩ := ih (S.erase i) (erase_ssubset hi)
      (sealed_delete hs' hmax (residual_bound R a _ i)) hdel
    have hl : Ladder β S h H := .more hi (show j.E = S from rfl) rfl hL
    refine ⟨H,hl,fun l hle => ?_⟩
    rcases hle.eq_or_lt with he | hl'
    · subst l
      refine ⟨S,Subset.rfl,rfl,?_⟩
      rw [ladder_mass hl R a Subset.rfl]
      linarith only [ht]
    · obtain ⟨T,hT,hc',hb'⟩ := hu l (by rw [card_erase_of_mem hi];omega)
      exact ⟨T,hT.trans (erase_subset _ _),hc',hb'⟩

theorem adversary (R : Rule ι) (a : ι → ℝ) (hb : Profile β) :
    ∃ H, Ladder β univ [] H ∧ Witnesses a β (residual R a H) := by
  have hs : Sealed a (residual R a []) univ := fun _ _ j hj => (hj (mem_univ j)).elim
  have ht : amt (residual R a []) univ ≤ tail a β (univ : Finset ι).card +
      quota β (univ : Finset ι).card := by rw [card_univ,tail_top,sub_add_cancel];exact le_rfl
  obtain ⟨H,hL,hu⟩ := adversary_from R a hb hs ht
  rw [card_univ] at hu
  refine ⟨H,hL,fun k hk => ?_⟩
  obtain ⟨T,_,ht',hv⟩ := hu k hk
  exact ⟨T,ht',hv⟩

theorem water_exact (a : ι → ℝ) (hb : Profile β) :
    ∃ H, Ladder β univ [] H ∧ Feasible β H ∧
      (∀ k ≤ Fintype.card ι, ∃ S : Finset ι, S.card = k ∧
        amt (residual (water a) a H) S = tail a β k) ∧
      ∀ t, deficit (residual (water a) a H) t = envelope a β t := by
  obtain ⟨H,hL,hw⟩ := adversary (water a) a hb
  have hf := ladder_feasible hb hL
  refine ⟨H,hL,hf,fun k hk => ?_,fun t => le_antisymm
    (universal_upper a hb hf t) (witnesses_deficit hw t)⟩
  obtain ⟨S,hs,ht⟩ := hw k hk
  exact ⟨S,hs,le_antisymm ht (hs ▸ (water_floor a hb hf S))⟩

end Reserve
