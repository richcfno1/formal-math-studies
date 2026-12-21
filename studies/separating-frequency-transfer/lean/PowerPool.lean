import Collect
import Products

namespace Slope
open Finset
variable {α I J : Type} [DecidableEq α] [Fintype I] [Fintype J]
  [Nonempty I]

def copies (s : ℕ) (F : Fam α) : Fam (Fin s × α) :=
  box (fun _ => F)

theorem copies_size (s : ℕ) (F : Fam α) : (copies s F).card = F.card ^ s := by
  simp [copies, box_size]

theorem copies_meet (s : ℕ) {F G H : Fam α} (m : Meets F G H) :
    Meets (copies s F) (copies s G) (copies s H) :=
  box_meets fun _ => m

theorem copies_degree {s : ℕ} {F : Fam α} (p : F.Nonempty) (x : Fin s × α) :
    (degree (copies s F) x : ℝ) = freq F x.2 * (F.card : ℝ)^s := by
  have hp := card_pos.mpr p
  have eq : freq (copies s F) x = freq F x.2 := box_freq _ (fun _ => p) x.1 x.2
  rw [freq, copies_size, Nat.cast_pow, div_eq_iff (by positivity)] at eq
  exact eq

variable [Fintype α] [Nonempty α]

set_option maxHeartbeats 1000000

/-- Off-diagonal intersections enter smaller families that absorb all further meets. -/
theorem pool {q : ℝ} (cap : Cap q) (hq : 0 ≤ q)
    (F : I → Fam α) (D : J → Fam α) (B : Fam α) (N : ℕ)
    (big : 2 ≤ N) (sz : ∀ i, (F i).card = N) (small : ∀ j, (D j).card < N)
    (sub : ∀ i, F i ⊆ B) (extra : ∀ j, D j ⊆ B)
    (self : ∀ i, IC (F i)) (cross : ∀ i k, i ≠ k → ∃ j, Meets (F i) (F k) (D j))
    (absorb : ∀ j, Meets (D j) B (D j)) :
    ∃ x : α, ∑ i, freq (F i) x ≤ q * Fintype.card I := by
  obtain ⟨x, _, low⟩ := exists_min_image univ (fun x => ∑ i, freq (F i) x) univ_nonempty
  refine ⟨x, sub_nonpos.mp ?_⟩
  apply drop_tail (show N - 1 < N by omega) _
    ((q + Fintype.card I) * Fintype.card J)
  intro s hs
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let P := fun i => copies s (F i)
  let E := univ.biUnion fun j => copies s (D j)
  let U := univ.biUnion P ∪ E
  have main (i) : P i ⊆ U :=
    fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
  have inside : U ⊆ copies s B := by
    intro a ha
    rcases mem_union.mp ha with hm | he
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
      exact box_mono (fun _ => sub i) hi
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      exact box_mono (fun _ => extra j) hj
  have pair (i k) (ne : i ≠ k) : Meets (P i) (P k) E := by
    obtain ⟨j, hj⟩ := cross i k ne
    exact fun a ha b hb => mem_biUnion.mpr
      ⟨j, mem_univ j, copies_meet s hj a ha b hb⟩
  have stable : Meets E U U := by
    intro a ha b hb
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j, mem_univ j, copies_meet s (absorb j) a hj b (inside hb)⟩)
  have ic : IC U := by
    intro a ha b hb
    rcases mem_union.mp ha with ha' | he
    · rcases mem_union.mp hb with hb' | he
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha'
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp hb'
        by_cases hik : i = k
        · subst k
          exact main i (copies_meet s (self i) a hi b hk)
        exact mem_union_right _ (pair i k hik a hi b hk)
      · rw [inter_comm]
        exact stable b he a ha
    exact stable a he b hb
  have large : 2 ≤ U.card := by
    obtain ⟨i⟩ := ‹Nonempty I›
    apply le_trans _ (card_le_card (main i))
    rw [show P i = copies s (F i) from rfl, copies_size, sz]
    exact big.trans (Nat.le_self_pow hs.ne' _)
  obtain ⟨y, hy⟩ := cap _ U ic large
  have es : E.card ≤ Fintype.card J * (N-1)^s := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : J, (N-1)^s := by
        refine sum_le_sum fun j _ => ?_
        rw [copies_size]
        exact Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (small j)) _
      _ = _ := by simp
  have us : U.card ≤ Fintype.card I * N^s + E.card := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply card_biUnion_le.trans
    simp [P, copies_size, sz]
  have hits : ∑ i, degree (P i) y ≤ degree U y + Fintype.card I * E.card := by
    apply collect (fun i => (P i).filter (fun a => y ∈ a)) _ E
      (fun i => filter_subset_filter _ (main i))
    intro i k ne a ha
    obtain ⟨hi, hk⟩ := mem_inter.mp ha
    simpa only [inter_self] using pair i k ne a (mem_filter.mp hi).1 a (mem_filter.mp hk).1
  have hs' : (∑ i, (degree (P i) y : ℝ)) ≤
      degree U y + (Fintype.card I : ℝ) * E.card := by exact_mod_cast hits
  have eq (i) : (degree (P i) y : ℝ) = freq (F i) y.2 * (N : ℝ)^s := by
    rw [← sz i]
    exact copies_degree (card_pos.mp (by rw [sz]; omega)) y
  simp_rw [eq] at hs'
  rw [← sum_mul] at hs'
  have m := mul_le_mul_of_nonneg_right (low y.2 (mem_univ _)) (show 0 ≤ (N : ℝ)^s by positivity)
  have hu : (U.card : ℝ) ≤ Fintype.card I * (N : ℝ)^s + E.card := by exact_mod_cast us
  have he : (E.card : ℝ) ≤ Fintype.card J * ((N-1 : ℕ) : ℝ)^s := by exact_mod_cast es
  linarith only [m, hs', hy, mul_le_mul_of_nonneg_left hu hq,
    mul_le_mul_of_nonneg_left he (show 0 ≤ q + (Fintype.card I : ℝ) by positivity)]

end Slope
