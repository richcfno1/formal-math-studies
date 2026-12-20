import Ferrers
import Conjecture

namespace ColumnHooks
open List
variable {d k n : ℕ}

theorem raise_cut (M : Mark d n) (j : ℕ) :
    high d (((low (d+j) M.pre).map Nat.succ) ++ M.post) =
        (low (d+j) M.pre).map Nat.succ ∧
    low d (((low (d+j) M.pre).map Nat.succ) ++ M.post) = M.post := by
  apply split_cut _ (fun _ hb => (M.lower _ hb).2)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  exact Nat.lt_succ_of_le (M.upper b ((mem_low _).mp hb).1)

/-- Insert the unique candidate having arm j. -/
def insertHook (M : Mark d n) (j : ℕ) (h : score M j = k) : Hook d k n where
  top := high (d+j) M.pre
  arm := j
  bot := (low (d+j) M.pre).map Nat.succ ++ M.post
  orderTop := M.orderPre.filter _
  orderBot := by
    refine pairwise_append.mpr ⟨pairwise_map.mpr ?_, M.orderPost, ?_⟩
    · exact (M.orderPre.filter _).imp fun {_ _} hb => Nat.succ_le_succ hb
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      have := M.upper x ((mem_low _).mp hx).1
      have := M.lower _ hb
      omega
  upper := fun _ ha => ((mem_high _).mp ha).2
  lower := by
    intro a ha
    rcases mem_append.mp ha with ha | ha
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      have := ((mem_low _).mp hx).2
      omega
    · have := M.lower _ ha; omega
  cell := by rw [(raise_cut M j).1,length_map]; exact h
  weight := by
    have hw := M.weight
    rw [← cut M.orderPre (d+j), sum_append] at hw
    rw [sum_append,sum_succ]
    unfold score at h
    omega

theorem erase_insert (M : Mark d n) (j : ℕ) (h : score M j = k) :
    eraseHook (insertHook M j h) = M := by
  have ht : (eraseHook (insertHook M j h)).pre = M.pre := by
    change high (d+j) M.pre ++ ((high d (((low (d+j) M.pre).map Nat.succ) ++ M.post)).map
      Nat.pred) = M.pre
    rw [(raise_cut M j).1, map_map, show Nat.pred ∘ Nat.succ = id by rfl, map_id, cut M.orderPre]
  have hb : (eraseHook (insertHook M j h)).post = M.post := (raise_cut M j).2
  generalize eraseHook (insertHook M j h) = N at ht hb ⊢
  cases N; cases M; congr

theorem image_iff (M : Mark d n) (k : ℕ) :
    (∃ H : Hook d k n, eraseHook H = M) ↔ ∃ j, score M j = k := by
  constructor
  · rintro ⟨H,rfl⟩
    exact ⟨_,score_erase H⟩
  · rintro ⟨j,h⟩
    exact ⟨_,erase_insert M j h⟩

theorem score_eventually (M : Mark d n) {j : ℕ} (hj : n ≤ j) :
    score M j = j + M.pre.length + 1 := by
  have hp : low (d+j) M.pre = M.pre := by
    apply filter_eq_self.mpr
    intro a ha
    apply decide_eq_true
    have hle := List.le_sum_of_mem ha
    have hw := M.weight
    omega
  rw [score,hp]

open Finset

/-- The exceptional hook lengths for a given marked partition. -/
def missing (M : Mark d n) :=
  Icc 1 (n+M.pre.length) \ (Finset.range n).image (score M)

theorem missing_count (M : Mark d n) : (missing M).card = M.pre.length := by
  have hs : (Finset.range n).image (score M) ⊆ Icc 1 (n+M.pre.length) := by
    refine image_subset_iff.mpr fun j hj => ?_
    have := score_strict M (Finset.mem_range.mp hj)
    rw [score_eventually _ le_rfl] at this
    exact mem_Icc.mpr ⟨Nat.succ_pos _,by omega⟩
  rw [missing,card_sdiff_of_subset hs,card_image_of_injective _ (score_strict M).injective,
    Nat.card_Icc,card_range]
  omega

theorem missing_iff (M : Mark d n) (hk : 1 ≤ k) :
    k ∈ missing M ↔ ¬ ∃ H : Hook d k n, eraseHook H = M := by
  rw [image_iff,missing,mem_sdiff,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨_,hl⟩,hn⟩ ⟨j,hj⟩
    by_cases hj' : j < n
    · exact hn ⟨j,Finset.mem_range.mpr hj',hj⟩
    · rw [score_eventually M (by omega)] at hj
      omega
  intro h
  refine ⟨⟨hk, ?_⟩, fun ⟨j,_,hj⟩ => h ⟨j,hj⟩⟩
  by_contra hc
  apply h
  refine ⟨k-M.pre.length-1,?_⟩
  rw [score_eventually M (by omega)]
  omega

end ColumnHooks
