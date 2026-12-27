import Threshold

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def fresh := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (J i) (J j)

theorem fresh_sub {T : Finset ι} (h : fresh J S) (hs : T ⊆ S) : fresh J T :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem member (a : ℝ) (ha : a ∈ cover J S) : ∃ i ∈ S, a ∈ J i := by
  induction S using Finset.induction_on with
  | empty =>
    rw [cover,Finset.sup_empty] at ha
    exact False.elim (Multiset.notMem_zero _ ha)
  | @insert i S _ ih =>
    rw [cover,Finset.sup_insert] at ha
    rcases Multiset.mem_union.mp ha with h|h
    · exact ⟨i,by simp,h⟩
    obtain ⟨j,hj,hb⟩ := ih h
    exact ⟨j,Finset.mem_insert_of_mem hj,hb⟩

theorem no_overlap (h : fresh J S) : reach J S = spent J S := by
  induction S using Finset.induction_on with
  | empty => simp [reach_empty,spent]
  | @insert i S hi ih =>
    have hs := ih (fresh_sub J _ h (Finset.subset_insert ..))
    have hd : Disjoint (J i) (cover J S) := by
      refine Multiset.disjoint_iff_ne.mpr fun a ha b hb => ?_
      obtain ⟨j,hj,hb⟩ := member J S b hb
      exact Multiset.disjoint_iff_ne.mp (h i (by simp) j (by simp [hj])
        (by rintro rfl; contradiction)) a ha b hb
    have he : cover J (insert i S) = J i + cover J S := by
      rw [cover,Finset.sup_insert]
      exact (Multiset.add_eq_union_iff_disjoint.mpr hd).symm
    rw [reach,he,Multiset.card_add,spent,Finset.sum_insert hi]
    exact congrArg ((J i).card + ·) hs

theorem attained_sub (h : reach J S = spent J S) {A : Finset ι} (ha : A ⊆ S) :
    reach J A = spent J A := by
  have h₁ := joined J (S \ A) A
  rw [Finset.sdiff_union_of_subset ha,h] at h₁
  have h₂ := cost_diff J S ha
  have h₃ := cost_bound J (S \ A)
  have h₄ := cost_bound J A
  omega

theorem distinct (h : reach J S = spent J S) : fresh J S := by
  intro i hi j hj hne
  have hsub : ({i,j} : Finset ι) ⊆ S := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have he := attained_sub J S h hsub
  rw [reach,cover,Finset.sup_insert,Finset.sup_singleton,spent,
    Finset.sum_insert (by simp [hne]),Finset.sum_singleton,price,price] at he
  exact Multiset.add_eq_union_iff_disjoint.mp
    (Multiset.eq_of_le_of_card_le (Multiset.union_le_add _ _)
      ((Multiset.card_add _ _).trans he.symm).le).symm

theorem full_iff : reach J S = spent J S ↔ fresh J S :=
  ⟨distinct J S,no_overlap J S⟩

end Herald
