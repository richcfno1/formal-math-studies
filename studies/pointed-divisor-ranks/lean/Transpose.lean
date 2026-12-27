import Enumeration

/-!
Swapping the number of vertices and the edge multiplicity preserves the
degree sequence. This module compares the numbers of classes at those degrees.
-/

open Finset
namespace Bundle

theorem swap_peak {n m r : ℤ} {x : ℤ × ℤ} (hx : x ∈ peaks n m r) :
    x.swap ∈ peaks m n r := by
  obtain ⟨⟨hp,hpn,ht,htm,ha⟩,he⟩ := mem_peaks.mp hx
  refine mem_peaks.mpr ⟨⟨ht,htm,hp,hpn,?_⟩,?_⟩
  · simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using ha
  · rw [gain_symm m n r, ← he]
    exact mul_comm _ _

theorem transpose_count (n m : ℕ) (r : ℤ) :
    specialCount m n r =
      ∑ x ∈ peaks n m r, (m + (defect r x).toNat - 1).choose (defect r x).toNat := by
  unfold specialCount
  refine sum_bij' (fun x _ => x.swap) (fun x _ => x.swap)
    (fun _ h => swap_peak h) (fun _ h => swap_peak h)
    (fun x _ => x.swap_swap) (fun x _ => x.swap_swap) ?_
  intro x _
  have he : defect r x.swap = defect r x := by
    unfold defect
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
  rw [he]

theorem more_labels {n m k : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hk : 0 < k) :
    (n + k - 1).choose k < (m + k - 1).choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  calc
    _ < (n + j.succ - 1).succ.choose j.succ := by
      rw [Nat.choose_succ_succ]
      have hp : 0 < (n + j.succ - 1).choose j := Nat.choose_pos (by omega)
      omega
    _ ≤ _ := Nat.choose_le_choose _ (by omega)

/-- In the positive-gain regime the transpose has strictly more minimum
classes precisely when some maximizing rectangle has positive defect. -/
theorem counts_order {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (r : ℤ) :
    specialCount n m r ≤ specialCount m n r ∧
    (specialCount n m r < specialCount m n r ↔ ∃ x ∈ peaks n m r, 0 < defect r x) := by
  rw [transpose_count n m r, specialCount]
  have hle (x : ℤ × ℤ) (_ : x ∈ peaks n m r) :
      (n + (defect r x).toNat - 1).choose (defect r x).toNat ≤
      (m + (defect r x).toNat - 1).choose (defect r x).toNat :=
    Nat.choose_le_choose _ (by omega)
  refine ⟨sum_le_sum hle, ?_, ?_⟩
  · intro h
    by_contra! he
    exact h.ne (sum_congr rfl (fun x hx => by
      have hz : (defect r x).toNat = 0 := by have := he x hx; omega
      simp [hz]))
  · rintro ⟨x,hx,hpos⟩
    exact sum_lt_sum hle ⟨x,hx,more_labels hn hnm (by omega)⟩

/-- At rank two only the two indicated rectangles can meet the candidate area. -/
theorem rank_two_candidates {n p t : ℤ} (hn : 3 ≤ n)
    (hf : Fits n (n + 1) 2 p t)
    (ha : (n - 1) * (n - 2) ≤ (n - p) * (n + 1 - t)) :
    (p = 1 ∧ t = 3) ∨ (p = 2 ∧ t = 2) := by
  obtain ⟨hp,hpn,ht,htm,harea⟩ := hf
  by_cases h₁ : p = 1
  · subst p
    rw [one_mul] at harea
    exact Or.inl ⟨rfl, by nlinarith⟩
  by_cases h₂ : p = 2
  · subst p
    right
    refine ⟨rfl, ?_⟩
    have : 2 ≤ t := by omega
    nlinarith
  have hsmall : (n - p) * (n + 1 - t) ≤ (n - 3) * n :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  exfalso
  linarith

theorem rank_two_gain {n : ℤ} (hn : 3 ≤ n) :
    gain n (n + 1) 2 = (n - 1) * (n - 2) := by
  have hf : Fits n (n+1) 2 1 3 := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hl : (n - 1) * (n - 2) ≤ gain n (n + 1) 2 := by
    simpa only [show n + 1 - 3 = n - 2 by omega] using le_gain hf
  have hg : 0 < gain n (n + 1) 2 := lt_of_lt_of_le (mul_pos (by omega) (by omega)) hl
  obtain ⟨p,t,hf',he⟩ := gain_spec hg
  rw [← he] at hl ⊢
  rcases rank_two_candidates hn hf' hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

theorem rank_two_peaks {n : ℤ} (hn : 3 ≤ n) :
    peaks n (n + 1) 2 = {(1,3),(2,2)} := by
  ext ⟨p,t⟩
  rw [mem_peaks, rank_two_gain hn, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hf,he⟩
    rcases rank_two_candidates hn hf he.ge with h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.1 h.2)
  · rintro (h|h) <;> cases h
    · exact ⟨⟨by decide, by dsimp; omega, by decide, by dsimp; omega, by decide⟩, by dsimp; ring⟩
    · exact ⟨⟨by decide, by dsimp; omega, by decide, by dsimp; omega, by decide⟩, by dsimp; ring⟩

/-- An infinite family with equal degree sequences and unequal class counts. -/
theorem rank_two_counts {n : ℕ} (hn : 3 ≤ n) :
    specialCount n ((n : ℤ) + 1) 2 = n + 1 ∧ specialCount (n + 1) n 2 = n + 2 := by
  rw [transpose_count n (n + 1) 2, specialCount, Nat.cast_add, Nat.cast_one,
    rank_two_peaks (show (3 : ℤ) ≤ n by omega)]
  have h₁ : defect 2 (1,3) = 0 := by decide
  have h₂ : defect 2 (2,2) = 1 := by decide
  simp [h₁, h₂]
  omega

end Bundle
