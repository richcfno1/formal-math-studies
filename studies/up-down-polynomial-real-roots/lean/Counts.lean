import Cut

noncomputable section
namespace Up
open Polynomial Finset

variable {S T : Finset ℕ} {r m : ℕ}

theorem cut (hr : r < m) (hm : m < S.card)
    (h : ∀ T : Finset ℕ, T.card = m → (perms T (· < r)).card = (m-1).choose r) :
    (perms S (fun i => i < r ∨ i+1 = m)).card + (perms S (· < r)).card =
      S.card.choose m * (m-1).choose r := by
  have dis : Disjoint (perms S (· < r)) (perms S (fun i => i < r ∨ i+1 = m)) := by
    refine disjoint_left.mpr ?_
    intro w hw ha
    obtain ⟨e,f⟩ := mem_perms.mp hw
    have l : m-1+1 < w.length := by rw [e.length]; omega
    have g := (mem_perms.mp ha).2 (m-1) l
    have := (f (m-1) l).mp (g.mpr (Or.inr (by omega)))
    omega
  rw [add_comm, ← card_union_of_disjoint dis]
  have bound : Set.MapsTo (fun w : List ℕ => (w.take m).toFinset) ↑(free S r m)
      ↑(S.powersetCard m) := by
    intro w hw
    have e := ((free_mem hr hm).mp hw).1
    have f : Uses S (w.take m ++ w.drop m) := by simpa using e
    apply mem_powersetCard.mpr
    exact ⟨f.split.2.1, by rw [List.toFinset_card_of_nodup f.split.1,List.length_take,
      e.length,min_eq_left hm.le]⟩
  refine (card_eq_sum_card_fiberwise bound).trans ?_
  calc
    _ = ∑ _T ∈ S.powersetCard m, (m-1).choose r := sum_congr rfl (fun T ht =>
      (fiber_card hr hm ht).trans (h _ (mem_powersetCard.mp ht).2))
    _ = _ := by rw [sum_const,card_powersetCard,smul_eq_mul]

theorem initial (hr : r < S.card) :
    (perms S (· < r)).card = (S.card-1).choose r := by
  induction r generalizing S with
  | zero =>
    rw [Nat.choose_zero_right, card_eq_one]
    refine ⟨S.sort (· ≤ ·),?_⟩
    ext w
    simp only [mem_singleton,mem_perms,Nat.not_lt_zero,sorted_iff]
    refine ⟨fun ⟨e,g⟩ => ?_, ?_⟩
    · rw [← e.2, (List.toFinset_sort _ e.1).mpr g]
    rintro rfl
    exact ⟨uses_sort _, pairwise_sort _ _⟩
  | succ r ih =>
    have g := cut (Nat.lt_succ_self r) hr (by
      intro T h
      simpa [h] using ih (S := T) (by omega))
    rw [Nat.succ_sub_one, Nat.choose_self,Nat.mul_one,ih (by omega)] at g
    have u : (fun i : ℕ => i < r ∨ i + 1 = r + 1) = (· < r+1) := by
      funext i
      exact propext (by omega)
    have c := Nat.choose_succ_succ (S.card-1) r
    rw [Nat.succ_eq_add_one (S.card-1),Nat.sub_add_cancel (by omega)] at c
    rw [u] at g
    simp only [Nat.succ_eq_add_one] at g c
    omega

theorem one_gap (hr : r < m) (hm : m < S.card) :
    (perms S (fun i => i < r ∨ i+1 = m)).card + (S.card-1).choose r =
      S.card.choose m * (m-1).choose r := by
  rw [← initial (hr.trans hm)]
  exact cut hr hm (fun T t => by rw [initial (by omega), t])
end Up
