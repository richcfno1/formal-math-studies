import LocalSections

/-! Seven vertices exclude equality with any repeated triple by parity.
Averaging carries a quantitative version to every higher order. -/
namespace ColoredF5
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {w : Weight V}

def repetitions (w : Weight V) : Weight V := fun e => if w e = 2 then 1 else 0

omit [DecidableEq V] in
theorem twice_le (w : Weight V) (S : Finset V) : 2 * mass (repetitions w) S ≤ mass w S := by
  rw [mass,mass,mul_sum]
  apply sum_le_sum
  intro e _
  unfold repetitions
  split <;> omega

omit [DecidableEq V] in
theorem none_iff : mass (repetitions w) S = 0 ↔ ¬ Repeat w S := by
  rw [mass,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Repeat,repetitions]

theorem survives {e : Finset V} {x : V} (he : e ∈ triples S) (hx : x ∉ e) :
    e ∈ triples (S.erase x) := by
  rw [erase_triples]
  exact mem_filter.mpr ⟨he,hx⟩

theorem Good.on7 (h : Good w) (cS : S.card = 7) :
    mass w S ≤ 35 ∧ (mass w S = 35 → ¬ Repeat w S) := by
  have a : ∀ x ∈ S, mass w (S.erase x) ≤ 20 :=
    fun x hx => (h.on6 (by rw [card_erase_of_mem hx,cS])).1
  have b := sum_le_sum a
  have l := sections w S
  have r : ∑ _x ∈ S, (20 : ℕ) = 140 := by simp [cS]
  rw [cS] at l
  refine ⟨by omega,?_⟩
  rintro eq ⟨e,he,u⟩
  have sat := (sum_eq_sum_iff_of_le a).mp (by omega)
  have q : mass w S = 2 * mass (repetitions w) S := by
    rw [mass,mass,mul_sum]
    apply sum_congr rfl
    intro f hf
    have small : #(e ∪ f) < S.card := by
      have := card_union_le e f
      have := (mem_powersetCard.mp he).2
      have := (mem_powersetCard.mp hf).2
      omega
    obtain ⟨x,hx,xef⟩ := exists_mem_notMem_of_card_lt_card small
    have em := survives he (show x ∉ e from fun t => xef (mem_union_left _ t))
    have fm := survives hf (show x ∉ f from fun t => xef (mem_union_right _ t))
    rcases (h.on6 (S := S.erase x) (by rw [card_erase_of_mem hx,cS])).2 (sat x hx) with t|t
    · obtain ⟨v,_,p⟩ := t
      simp only [repetitions,p f fm]
      split <;> decide
    · have := t e em
      omega
  omega

theorem Good.stability (h : Good w) (size : 7 ≤ S.card) :
    17 * mass w S + mass (repetitions w) S ≤ 17 * S.card.choose 3 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases size.eq_or_lt with e|e
    · have a := h.on7 e.symm
      have b := twice_le w S
      rw [← e,show Nat.choose 7 3 = 35 by decide]
      by_cases eq : mass w S = 35
      · rw [eq,none_iff.mpr (a.2 eq)]
      · omega
    have a : ∀ x ∈ S, 17 * mass w (S.erase x) + mass (repetitions w) (S.erase x) ≤
        17 * (S.card-1).choose 3 := by
      intro x hx
      have y := ih (S.erase x) (erase_ssubset hx) (by rw [card_erase_of_mem hx]; omega)
      rwa [card_erase_of_mem hx] at y
    have b := sum_le_sum a
    rw [sum_add_distrib,← mul_sum,sections,sections,sum_const,nsmul_eq_mul,Nat.cast_id,
      mul_left_comm S.card 17,choose_sections,mul_left_comm 17 (S.card-3),
      mul_left_comm 17 (S.card-3),← mul_add] at b
    exact Nat.le_of_mul_le_mul_left b (by omega)

theorem Good.large (h : Good w) (size : 7 ≤ S.card) :
    mass w S ≤ S.card.choose 3 ∧ (mass w S = S.card.choose 3 → plain w S) := by
  have q := h.stability size
  refine ⟨by omega,fun e => ?_⟩
  exact (h.light (none_iff.mp (by omega))).2 e

end ColoredF5
