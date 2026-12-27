import Blocks

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

def Equalizes (z : Table V) : Prop := ∀ r s, average z r = average z s

def Anonymous (z : Table V) : Prop := ∀ A, ∀ i ∈ A, ∀ j ∈ A, z i A = z j A

variable {z : Table V}

theorem equalizer (h : Equalizes z) : Anonymous z := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a ha b hb
    by_cases d : a = b
    · rw [d]
    obtain ⟨r,g⟩ := block_exists ha hb d
    have e := sub_eq_zero.mpr (h r (r * Equiv.swap a b))
    unfold average at e
    rw [← sum_sub_distrib] at e
    simp_rw [block_change z g] at e
    rw [sum_eq_single_of_mem S (mem_univ S)] at e
    · simpa [ha, hb, sub_eq_zero] using e
    intro T _ t
    split
    · rename_i f
      exact sub_eq_zero.mpr (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨f.1,t⟩) a f.2.1 b f.2.2)
    rfl

theorem equalizer_iff : Equalizes z ↔ Anonymous z := by
  refine ⟨equalizer, fun h r s => sum_congr rfl fun A _ => ?_⟩
  by_cases e : A.Nonempty
  · obtain ⟨a,ha,x⟩ := A.exists_min_image r e
    obtain ⟨b,hb,y⟩ := A.exists_min_image s e
    rw [score_first z ha x, score_first z hb y, h A a ha b hb]
  simp [not_nonempty_iff_eq_empty.mp e, score]

def loss (n : ℕ) : ℝ := 1 / (n : ℝ) - (5 - n) / 6

theorem loss_exact {n : ℕ} (hn : 0 < n) : 0 ≤ loss n ∧ (loss n = 0 ↔ n = 2 ∨ n = 3) := by
  by_cases small : n ≤ 3
  · have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h with e|e|e <;> norm_num [loss, e]
  have d : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have e : 0 < loss n := by
    unfold loss
    rw [sub_pos, lt_div_iff₀ (by linarith : (0 : ℝ) < n)]
    nlinarith
  exact ⟨e.le, iff_of_false e.ne' (by omega)⟩

-- Even a single unconditional budget suffices for the dual theorem.
structure Budget (z : Table V) (p : ℝ) : Prop where
  pos : ∀ A, ∀ i ∈ A, 0 ≤ z i A
  mass : ∑ A, marginal z A = 1
  mean : ∑ A, (A.card : ℝ) * marginal z A = 1 + m V * p

def Small (z : Table V) : Prop :=
  ∀ A, A.card ≠ 2 → A.card ≠ 3 → ∀ i ∈ A, z i A = 0

variable {p : ℝ}

theorem loss_identity (h : Budget z p) :
    uniform V (average z) - value V p = ∑ A, loss A.card * marginal z A := by
  have d (A : Finset V) : loss A.card * marginal z A =
      marginal z A / A.card - (5/6 * marginal z A - 1/6 * (A.card * marginal z A)) := by
    unfold loss; ring
  unfold average
  rw [expect_sum _ univ (score z)]
  simp only [d, mean_score, sum_sub_distrib, ← mul_sum, h.mass, h.mean, value, u]
  ring

theorem loss_test (h : Budget z p) :
    value V p ≤ uniform V (average z) ∧ (uniform V (average z) = value V p ↔ Small z) := by
  have nn (A : Finset V) : 0 ≤ loss A.card * marginal z A := by
    by_cases e : A.Nonempty
    · exact mul_nonneg (loss_exact (card_pos.mpr e)).1 (sum_nonneg (h.pos A))
    simp [not_nonempty_iff_eq_empty.mp e, marginal]
  rw [← sub_nonneg, ← sub_eq_zero, loss_identity h, sum_eq_zero_iff_of_nonneg (fun A _ => nn A)]
  refine ⟨sum_nonneg (fun A _ => nn A), ?_⟩
  constructor
  · intro d A n2 n3 i hi
    have g := (loss_exact (card_pos.mpr ⟨i,hi⟩)).2
    have f := (mul_eq_zero.mp (d A (mem_univ A))).resolve_left (mt g.mp (not_or.mpr ⟨n2,n3⟩))
    exact (sum_eq_zero_iff_of_nonneg (h.pos A)).mp f i hi
  intro d A _
  by_cases e : A.card = 2 ∨ A.card = 3
  · rw [(loss_exact (show 0 < A.card by omega)).2.mpr e, zero_mul]
  rw [marginal, sum_eq_zero (d A (not_or.mp e).1 (not_or.mp e).2), mul_zero]

end Rescue
