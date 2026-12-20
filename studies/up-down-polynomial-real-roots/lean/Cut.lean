import Signature

noncomputable section
namespace Up
open Polynomial Finset

open scoped Classical
variable {S T : Finset ℕ} {w : List ℕ} {r m : ℕ}

theorem sorted_iff : Matches w (fun _ => False) ↔ w.Pairwise (· ≤ ·) := by
  simp only [Matches, iff_false, not_lt, List.pairwise_iff_getElem]
  refine ⟨?_, fun e i hi => e i (i+1) (by omega) hi (by omega)⟩
  intro e i j hi hj lt
  induction j with
  | zero => omega
  | succ j ih =>
    obtain h|h := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt)
    · subst j
      exact e i hj
    exact le_trans (ih (by omega) h) (e j hj)

def free (S : Finset ℕ) (r m : ℕ) :=
  perms S (fun i => i < r) ∪ perms S (fun i => i < r ∨ i + 1 = m)

theorem free_mem (hr : r < m) (hm : m < S.card) :
    w ∈ free S r m ↔ Uses S w ∧ Matches (w.take m) (· < r) ∧
      Matches (w.drop m) (fun _ => False) := by
  simp only [free, mem_union, mem_perms, ← and_or_left]
  apply and_congr_right
  intro hw
  have eq := hw.length
  constructor
  · intro g
    constructor
    · intro i hi
      have hi' := hi
      rw [List.length_take] at hi'
      rw [List.getElem_take, List.getElem_take]
      exact g.elim (fun e => e i _) (fun e => (e i _).trans (or_iff_left (by omega)))
    · intro i hi
      rw [List.getElem_drop, List.getElem_drop]
      exact g.elim (fun e => (e (m+i) _).trans (iff_false_intro (by omega)))
        (fun e => (e (m+i) _).trans (iff_false_intro (by omega)))
  · rintro ⟨a,b⟩
    have e : ∀ i, ∀ h : i+1 < w.length, i+1 ≠ m → (w[i+1] < w[i] ↔ i < r) := by
      intro i h ne
      obtain l|l := lt_or_gt_of_ne ne
      · have d := a i (by rw [List.length_take]; omega)
        rw [List.getElem_take, List.getElem_take] at d
        exact d
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
        have d := b j (by rw [List.length_drop]; omega)
        rw [List.getElem_drop,List.getElem_drop] at d
        exact d.trans (iff_false_intro (by omega)).symm
    by_cases g : w[m-1+1] < w[m-1]
    · right
      intro i hi
      by_cases v : i+1 = m
      · have : i = m-1 := by omega
        subst i
        exact iff_of_true g (Or.inr v)
      · exact (e i hi v).trans (or_iff_left v).symm
    · left
      intro i hi
      by_cases v : i+1 = m
      · have : i = m-1 := by omega
        subst i
        exact iff_of_false g (by omega)
      · exact e i hi v

theorem fiber_card (hr : r < m) (hm : m < S.card) (ht : T ∈ S.powersetCard m) :
    ((free S r m).filter (fun w => (w.take m).toFinset = T)).card =
      (perms T (· < r)).card := by
  obtain ⟨sub,ct⟩ := mem_powersetCard.mp ht
  apply card_nbij' (List.take m) (fun a => a ++ (S \ T).sort (· ≤ ·))
  · intro w hw
    obtain ⟨hw,t⟩ := mem_filter.mp hw
    obtain ⟨e,p,_⟩ := (free_mem hr hm).mp hw
    have f : Uses S (w.take m ++ w.drop m) := by simpa using e
    exact mem_perms.mpr ⟨⟨f.split.1,t⟩,p⟩
  · intro w hw
    obtain ⟨e,p⟩ := mem_perms.mp hw
    have len := e.length.trans ct
    apply mem_filter.mpr
    rw [free_mem hr hm, ← len, List.take_left, List.drop_left]
    exact ⟨⟨e.join (uses_sort _) sub, p, sorted_iff.mpr (pairwise_sort _ _)⟩,e.2⟩
  · intro w hw
    obtain ⟨ha,rfl⟩ := mem_filter.mp hw
    obtain ⟨e,_,p⟩ := (free_mem hr hm).mp ha
    have f : Uses S (w.take m ++ w.drop m) := by simpa using e
    obtain ⟨a,t⟩ := f.split.2.2
    rw [← t, (List.toFinset_sort _ a).mpr (sorted_iff.mp p)]
    exact List.take_append_drop _ _
  · intro w hw
    have len := (mem_perms.mp hw).1.length.trans ct
    rw [← len,List.take_left]
end Up
