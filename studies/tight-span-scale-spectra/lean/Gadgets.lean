import Quartet
import Mathlib.Data.Fintype.EquivFin

namespace SpanScale
noncomputable section
open Finset
variable {I : Type}

def site (r : I → ℕ) (f : I → ℝ) (H : ℝ) (i : I × Bool) :=
  4*H*(r i.1 : ℝ) + if i.2 then f i.1 else 0

theorem distant_sites {r : I → ℕ} {f : I → ℝ} {H : ℝ} (hH : 0 < H)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ H) {i j : I × Bool} (hr : r i.1 < r j.1) :
    H < site r f H j - site r f H i := by
  have hc : (r i.1 : ℝ) + 1 ≤ (r j.1 : ℝ) := by exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*H by linarith)
  rw [mul_add,mul_one] at hm
  unfold site
  split_ifs <;> linarith [(h i.1).1,(h i.1).2,(h j.1).1,(h j.1).2]

theorem local_gap {r : I → ℕ} {f : I → ℝ} {H s : ℝ} (hH : 0 < H)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ H) (hi : Function.Injective r) (hs : 0 < s) (hm : s ≤ H) :
    (∃ i j, |site r f H i - site r f H j| = s) ↔ ∃ i, f i = s := by
  constructor
  · rintro ⟨i,j,he⟩
    have hab := abs_le.mp (he.le.trans hm)
    rcases lt_trichotomy (r i.1) (r j.1) with ha|ha|ha
    · linarith [distant_sites hH h (i := i) (j := j) ha]
    · have eq := hi ha
      refine ⟨j.1,?_⟩
      unfold site at he
      rw [eq] at he
      split_ifs at he <;> simp only [add_sub_add_left_eq_sub,sub_self,sub_zero,
        zero_sub,abs_neg,abs_zero,abs_of_nonneg (h j.1).1] at he <;> linarith
    · linarith [distant_sites hH h (i := j) (j := i) ha]
  · rintro ⟨i,hi⟩
    exact ⟨(i,true),(i,false),by simp [site,hi,abs_of_pos hs]⟩

def enumerateSites [Fintype I] (i : I) : ℕ := (Fintype.equivFin I i).val

theorem enumerate_inj [Fintype I] : Function.Injective (enumerateSites (I := I)) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)

def host [Fintype I] (f : I → ℝ) (H : ℝ) :=
  spine (site enumerateSites f H) H

theorem realize_list [Fintype I] (f : I → ℝ) {H : ℝ} (hH : 0 < H)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ H) :
    MetricLaw (host f H) ∧ TreeLaw (host f H) ∧
    ∀ s, 0 < s → (Embeds (host f H) quartet s ↔ ∃ i, f i = s) := by
  refine ⟨spine_metric _ hH,spine_tree _ hH,fun s hs => ?_⟩
  rw [host,spine_test hH hs]
  constructor
  · exact fun p => (local_gap hH h enumerate_inj hs p.1).mp p.2
  · rintro ⟨i,hi⟩
    have hm := hi ▸ (h i).2
    exact ⟨hm,(local_gap hH h enumerate_inj hs hm).mpr ⟨i,hi⟩⟩

theorem arbitrary_spectrum (A : Finset ℝ) (ha : ∀ a ∈ A, 0 < a) :
    let J := ↥(insert 0 A : Finset ℝ)
    ∃ D : MatrixOn ((J × Bool) × Bool), MetricLaw D ∧ TreeLaw D ∧
      ∀ s, 0 < s → (Embeds D quartet s ↔ s ∈ A) := by
  let S := insert (0 : ℝ) A
  have hn : S.Nonempty := ⟨0,mem_insert_self _ _⟩
  let H := S.max' hn + 1
  have hH : 0 < H := by
    have hm : 0 ≤ S.max' hn := le_max' S 0 (mem_insert_self _ _)
    unfold H
    linarith
  let f (i : S) : ℝ := i.val
  have hf (i : S) : 0 ≤ f i ∧ f i ≤ H := by
    change 0 ≤ i.val ∧ i.val ≤ S.max' hn + 1
    constructor
    · rcases mem_insert.mp i.property with h|h
      · exact h.ge
      exact (ha i.val h).le
    · linarith [le_max' S i.val i.property]
  obtain ⟨hm,ht,hs⟩ := realize_list f hH hf
  refine ⟨host f H,hm,ht,fun s h => (hs s h).trans ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact (mem_insert.mp i.property).resolve_left h.ne'
  · intro h
    exact ⟨⟨s,mem_insert_of_mem h⟩,rfl⟩

end
end SpanScale
