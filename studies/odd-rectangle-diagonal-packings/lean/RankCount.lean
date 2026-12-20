import Grid

open Finset
namespace OddGrids

/-- Count an injective integer label in a half-open interval. -/
theorem rank_interval {S : Finset Point} (f : Point → ℤ) {l u : ℤ}
    (h : l ≤ u) (hf : ∀ a ∈ S, l ≤ f a ∧ f a < u)
    (hin : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    (S.card : ℤ) ≤ u-l := by
  have hc : S.card ≤ (Ico l u).card := card_le_card_of_injOn f
    (fun a ha => mem_Ico.mpr (hf a ha)) (fun a ha b hb => hin a ha b hb)
  rw [Int.card_Ico] at hc
  omega

/-- Fibers at level j use distinct labels in [j,C-j). -/
theorem rank_count (S : Finset Point) (level label : Point → ℤ) {k C : ℤ}
    (hk : 0 ≤ k) (hC : 2*k-2 ≤ C)
    (hs : ∀ a ∈ S, 0 ≤ level a ∧ level a < k ∧
       level a ≤ label a ∧ label a < C-level a)
    (hin : ∀ a ∈ S, ∀ b ∈ S, level a = level b → label a = label b → a = b) :
    (S.card : ℤ) ≤ k*(C-k+1) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, k=(t:ℤ) := ⟨k.toNat, by omega⟩
  clear hk
  induction t generalizing S with
  | zero =>
    have he : S=∅ := by
      ext a
      simp only [notMem_empty,iff_false]
      intro ha
      have := hs a ha
      omega
    simp [he]
  | succ t ih =>
    let U := S.filter fun x => level x=t
    let V := S.filter fun x => ¬level x=t
    have hU : (U.card:ℤ) ≤ C-t-t := by
      refine rank_interval label (by omega) ?_ ?_
      · intro a ha
        obtain ⟨ha',he⟩ := mem_filter.mp ha
        have := hs a ha'
        omega
      · intro a ha b hb
        obtain ⟨ha',he⟩ := mem_filter.mp ha
        obtain ⟨hb',hf⟩ := mem_filter.mp hb
        exact hin a ha' b hb' (he.trans hf.symm)
    have hV : (V.card:ℤ) ≤ t*(C-t+1) := by
      refine ih V ?_ (by omega) ?_
      · intro a ha b hb
        exact hin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      · intro a ha
        obtain ⟨ha',he⟩ := mem_filter.mp ha
        have := hs a ha'
        omega
    have he : U.card+V.card=S.card := card_filter_add_card_filter_not ..
    rw [← he]
    push_cast
    linarith

end OddGrids
