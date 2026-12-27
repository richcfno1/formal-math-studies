import Balance

/-! Identification by forcing just one first tie and asking for two new types. -/

namespace Coupons
open Finset
noncomputable section

variable {α Ω : Type} [Fintype α] [Fintype Ω]

/-- A terminal coverage target. Taking level k and target k times the
alphabet size tests completion of k copies of every type. -/
def target (α : Type) [Fintype α] (k r : ℕ) : Prize α where
  reward x _ := if r ≤ cap x k then 1 else 0
  bounds x _ := by split <;> norm_num
  mono x y _ _ h _ := by
    have hxy : cap x k ≤ cap y k := h k
    split <;> split <;> norm_num
    omega

theorem cap_full (x : Stock α) (k : ℕ) :
    Fintype.card α * k ≤ cap x k ↔ ∀ i, k ≤ x i := by
  have ht : (∑ _ : α, k) = Fintype.card α * k := by simp
  constructor
  · intro h i
    by_contra hh
    have hl : cap x k < ∑ _ : α, k := sum_lt_sum (fun j _ => min_le_right _ _)
      ⟨i, mem_univ _, lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge hh)⟩
    rw [ht] at hl
    exact hl.not_ge h
  · intro h
    rw [cap, ← ht]
    exact sum_le_sum fun i _ => le_min (h i) le_rfl

/-- A path prize can check simultaneous requirements at any selection of
deadlines. The first requirement is at termination, the next one round earlier. -/
def Meets : List (ℕ × ℕ) → Record → Prop
  | [], _ => True
  | _ :: _, [] => False
  | (k,r) :: D, x :: h => r ≤ x k ∧ Meets D h

omit [Fintype α] [Fintype Ω] in
theorem meets_mono (D : List (ℕ × ℕ)) (h k : Record) (hk : List.Forall₂ (· ≤ ·) h k) :
    Meets D h → Meets D k := by
  induction D generalizing h k with
  | nil => simp [Meets]
  | cons d D ih =>
    cases hk with
    | nil => simp [Meets]
    | cons hv ht =>
      exact fun a => ⟨a.1.trans (hv _), ih _ _ ht a.2⟩

def deadlines (α : Type) [Fintype α] (D : List (ℕ × ℕ)) : Prize α := by
  classical
  exact {
    reward := fun x h => if Meets D (cap x :: h) then 1 else 0
    bounds := by intro x h; split <;> norm_num
    mono := by
      intro x y h k hc hk
      have a := meets_mono D _ _ (.cons hc hk)
      split <;> split <;> norm_num
      exact ‹¬Meets D (cap y :: k)› (a ‹Meets D (cap x :: h)›)
  }

variable [DecidableEq α] (L : Law α Ω)

def Universal : Prop :=
  ∀ (n : ℕ) (U : Prize α) (x : Stock α) (P G : Plan L), Greedy G →
    play L U P n x [] [] ≤ play L U G n x [] []

/-- One copy is already present for every type outside M. -/
def missing (M : Finset α) : Stock α := fun i => if i ∈ M then 0 else 1

def testPrize (M : Finset α) := target α 1 (cap (missing M) 1 + 2)

/-- A priority rule that agrees with the default outside a chosen outcome. -/
def priority (a : Ω) (i : α) : Plan L := by
  classical
  exact {
    pick := fun _ x w => if w = a ∧ Least L x w i then i else firstMin L x w
    legal := by
      intro _ x w
      split
      · exact (‹w = a ∧ Least L x w i›).2.1
      · exact (firstMin_spec L x w).1
  }

omit [Fintype α] [DecidableEq α] in
theorem priority_greedy (a : Ω) (i : α) : Greedy (priority L a i) := by
  classical
  intro _ x w
  simp only [priority]
  split
  · exact (‹w = a ∧ Least L x w i›).2.2
  · exact (firstMin_spec L x w).2

omit [Fintype α] in
theorem priority_first (a : Ω) (i : α) (M : Finset α) (hi : i ∈ L.menu a) (hm : i ∈ M) :
    (priority L a i).pick [] (missing M) a = i := by
  classical
  have hl : Least L (missing M) a i := ⟨hi, fun j _ => by simp [missing, hm]⟩
  simp [priority, hl]

/-- One more new type is retained exactly when some eligible type appears. -/
theorem last_round (M : Finset α) (G : Plan L) (hg : Greedy G)
    (a : Ω) (i : α) (hi : i ∈ M) :
    play L (testPrize M) G 1 (takeOne (missing M) i) [cap (missing M)] [a] =
      hit L (M.erase i) := by
  let y := takeOne (missing M) i
  have hy (k : α) : y k < 1 ↔ k ∈ M.erase i := by
    by_cases h : k = i
    · subst k; simp [y, takeOne, missing, hi]
    · by_cases hm : k ∈ M <;> simp [y, takeOne, missing, hm, h]
  have hc : cap y 1 = cap (missing M) 1 + 1 := by
    simp [y, cap_take, missing, hi]
  rw [play, hit]
  apply congrArg (mean L)
  funext b
  let j := G.pick [a] y b
  have hj : j ∈ M.erase i ↔ (L.menu b ∩ M.erase i).Nonempty := by
    constructor
    · exact fun h => ⟨j, mem_inter.mpr ⟨G.legal [a] y b, h⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨hm, hu⟩ := mem_inter.mp hk
      exact (hy j).mp (lt_of_le_of_lt (hg [a] y b k hm) ((hy k).mpr hu))
  change (if cap (missing M) 1 + 2 ≤ cap (takeOne y j) 1 then (1:ℝ) else 0) = _
  simp only [cap_take y j, hc, hy, hj, win]
  split <;> simp

theorem two_round_identity (a : Ω) (i j : α) (M : Finset α)
    (hi : i ∈ L.menu a) (hj : j ∈ L.menu a) (hmi : i ∈ M) (hmj : j ∈ M) :
    play L (testPrize M) (priority L a i) 2 (missing M) [] [] -
      play L (testPrize M) (priority L a j) 2 (missing M) [] [] =
      L.prob a * (hit L (M.erase i) - hit L (M.erase j)) := by
  classical
  let F (k : α) (b : Ω) := play L (testPrize M) (priority L a k) 1
    (takeOne (missing M) ((priority L a k).pick [] (missing M) b)) [cap (missing M)] [b]
  have atA (k : α) (hk : k ∈ L.menu a) (hm : k ∈ M) : F k a = hit L (M.erase k) := by
    unfold F
    rw [priority_first L a k M hk hm]
    exact last_round L M _ (priority_greedy L a k) a k hm
  have away (b : Ω) (hb : b ≠ a) : F i b = F j b := by
    have h (k : α) : (priority L a k).pick [] (missing M) b =
        firstMin L (missing M) b := by simp [priority, hb]
    unfold F
    rw [h, h]
    by_cases hm : firstMin L (missing M) b ∈ M
    · exact (last_round L M _ (priority_greedy L a i) b _ hm).trans
        (last_round L M _ (priority_greedy L a j) b _ hm).symm
    · have hz : cap (takeOne (missing M) (firstMin L (missing M) b)) 1 =
          cap (missing M) 1 := by simp [cap_take, missing, hm]
      have no (G : Plan L) : play L (testPrize M) G 1
          (takeOne (missing M) (firstMin L (missing M) b)) [cap (missing M)] [b] = 0 := by
        rw [play, ← mean_const L 0]
        apply congrArg (mean L)
        funext z
        simp only [play, testPrize, target, cap_take _ (G.pick _ _ _), hz]
        split <;> split <;> first | rfl | omega
      rw [no, no]
  change mean L (F i) - mean L (F j) = _
  rw [mean, mean, ← sum_sub_distrib, sum_eq_single a]
  · rw [atA i hi hmi, atA j hj hmj, mul_sub]
  · intro b _ hb
    rw [away b hb, sub_self]
  · simp

/-- The unconditional gap is divided by the probability of the designated
first outcome. The undivided version remains meaningful at probability zero. -/
def TwoRound (ε : ℝ) : Prop :=
  ∀ a i j M, i ∈ L.menu a → j ∈ L.menu a → i ∈ M → j ∈ M →
    play L (testPrize M) (priority L a i) 2 (missing M) [] [] -
      play L (testPrize M) (priority L a j) 2 (missing M) [] [] ≤ L.prob a * ε

theorem flip_erase (i j : α) (M : Finset α) (hi : i ∈ M) (hj : j ∈ M) :
    flip i j (M.erase i) = M.erase j := by
  ext k
  rw [mem_flip, mem_erase, mem_erase]
  by_cases ht : i = j
  · subst j; simp
  by_cases hk : k = i
  · subst k; simp [hi, hj, ht, Ne.symm ht]
  by_cases hk' : k = j
  · subst k; simp
  rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  simp [hk, hk']

theorem flip_fixed (i j : α) (A : Finset α) (h : i ∈ A ↔ j ∈ A) :
    flip i j A = A := by
  ext k
  rw [mem_flip]
  by_cases hk : k = i
  · subst k; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases hk' : k = j
  · subst k; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hk hk']

theorem two_round_iff (ε : ℝ) (he : 0 ≤ ε) : TwoRound L ε ↔ Tolerance L ε := by
  constructor
  · intro ht i j hl A
    obtain ⟨a, ha, hi, hj⟩ := hl
    have pair (s t : α) (hs : s ∈ L.menu a) (ht' : t ∈ L.menu a) (hn : s ∉ A) (hm : t ∈ A) :
        hit L A ≤ hit L (flip s t A) + ε := by
      let M := insert s A
      have hms : s ∈ M := mem_insert_self _ _
      have hmt : t ∈ M := mem_insert_of_mem hm
      have h := ht a s t M hs ht' hms hmt
      rw [two_round_identity L a s t M hs ht' hms hmt, mul_le_mul_iff_right₀ ha,
        ← flip_erase s t M hms hmt, show M.erase s = A from erase_insert hn] at h
      linarith
    by_cases hsi : i ∈ A <;> by_cases hsj : j ∈ A
    · rw [flip_fixed i j A (iff_of_true hsi hsj)]
      exact le_add_of_nonneg_right he
    · rw [show flip i j A = flip j i A by simp only [flip, Equiv.swap_comm i j]]
      exact pair j i hj hi hsj hsi
    · exact pair i j hi hj hsi hsj
    · rw [flip_fixed i j A (iff_of_false hsi hsj)]
      exact le_add_of_nonneg_right he
  · intro ht a i j M hi hj hmi hmj
    rw [two_round_identity L a i j M hi hj hmi hmj]
    rcases (L.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    have h := ht i j ⟨a, ha, hi, hj⟩ (M.erase i)
    rw [flip_erase i j M hmi hmj] at h
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le

theorem universal_iff_two : Universal L ↔ TwoRound L 0 := by
  constructor
  · intro hu a i j M _ _ _ _
    rw [mul_zero, sub_nonpos]
    exact hu _ _ _ _ _ (priority_greedy L a j)
  · intro ht n U x P G hg
    simpa only [mul_zero, add_zero] using
      regret L U 0 le_rfl ((two_round_iff L 0 le_rfl).mp ht) P G hg n x

theorem tested_regret (ε : ℝ) (he : 0 ≤ ε) (ht : TwoRound L ε)
    (U : Prize α) (P G : Plan L) (hg : Greedy G) (n : ℕ) (x : Stock α) :
    play L U P n x [] [] ≤ play L U G n x [] [] + (n.choose 2 : ℝ) * ε :=
  regret L U ε he ((two_round_iff L ε he).mp ht) P G hg n x

end
end Coupons
