import Upper
/-! A finite family of benchmark-feasible inputs. The eligibility sets shrink
by one at each step. A distinct offline machine can take each whole job. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

inductive Ladder (β : ℕ → ℝ) : Finset ι → List (Job ι) → List (Job ι) → Prop
  | stop (h : List (Job ι)) : Ladder β ∅ h h
  | more {S h H} {i : ι} {j : Job ι} (hi : i ∈ S)
      (he : j.E = S) (hv : j.work = β (S.card-1))
      (next : Ladder β (S.erase i) (j :: h) H) : Ladder β S h H

variable {j : Job ι} {h H : List (Job ι)}

omit [Fintype ι] in
theorem quota_split (β : ℕ → ℝ) (hi : i ∈ S) :
    quota β S.card = quota β (S.erase i).card + β (S.card-1) := by
  have he := card_erase_add_one hi
  have ht := quota_succ β (S.erase i).card
  rw [he,card_erase_of_mem hi] at ht
  rwa [card_erase_of_mem hi]

omit [Fintype ι] in
theorem ladder_length (hl : Ladder β S h H) : H.length = h.length + S.card := by
  induction hl with
  | stop => simp
  | more hi _ _ _ ih =>
    rw [ih,List.length_cons]
    have he := card_erase_add_one hi
    omega

theorem ladder_mass (hl : Ladder β S h H) (R : Rule ι) (a : ι → ℝ) (ht : S ⊆ T) :
    amt (residual R a H) T = amt (residual R a h) T - quota β S.card := by
  induction hl with
  | stop => simp [quota]
  | more hi he hv _ ih =>
    rw [ih ((erase_subset _ _).trans ht),
      step_amt R a _ (he.subset.trans ht), hv, quota_split β hi]
    ring

def packOne (i : ι) (t : ℝ) (j : ι) := if j = i then t else 0

theorem packOne_valid (hi : i ∈ j.E) : Valid j (packOne i j.work) := by
  refine ⟨fun k => ?_,fun k hk => ?_,by simp [total,amt,packOne]⟩
  · unfold packOne
    split
    · exact j.pos
    · exact le_rfl
  · exact ite_eq_right fun (e : k = i) => hk (e.symm ▸ hi)

omit [Fintype ι] in
theorem quota_drop (hb : Profile β) (hi : i ∈ S) (T : Finset ι) :
    amt (packOne i (β (S.card-1))) T + quota β (T ∩ S.erase i).card ≤
      quota β (T ∩ S).card := by
  simp only [amt,packOne,inter_erase,sum_ite_eq']
  by_cases ht : i ∈ T
  · rw [ite_eq_left ht,quota_split β (mem_inter.mpr ⟨ht,hi⟩),add_comm]
    exact add_le_add_right (hb.decreasing (Nat.sub_le_sub_right
      (card_le_card inter_subset_right) 1)) _
  · rw [ite_eq_right ht,zero_add,erase_eq_of_notMem (show i ∉ T ∩ S from
      fun hv => ht (mem_inter.mp hv).1)]

theorem ladder_allocation (hb : Profile β) (hl : Ladder β S h H) (hx : Allocation h x) :
    ∃ y, Allocation H y ∧
      ∀ T : Finset ι, amt y T ≤ amt x T + quota β (T ∩ S).card := by
  induction hl generalizing x with
  | stop =>
    exact ⟨_,hx,fun _ => by simp [quota]⟩
  | @more S h H i j hi he hv _ ih =>
    have hp := packOne_valid (j := j) (i := i) (he.symm ▸ hi)
    obtain ⟨y,hy,ht⟩ := ih (Allocation.step hx hp)
    refine ⟨_,hy,fun T => ?_⟩
    have hu := ht T
    have hd := quota_drop hb hi T
    rw [amt,amt,sum_add_distrib,hv] at hu
    unfold amt at hd ⊢
    linarith only [hu,hd]

theorem ladder_feasible (hb : Profile β) (hl : Ladder β univ [] H) : Feasible β H := by
  obtain ⟨x,hx,he⟩ := ladder_allocation hb hl Allocation.empty
  exact ⟨_,hx,fun T => by simpa [amt] using he T⟩

end Reserve
