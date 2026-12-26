import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sharpness via balanced perturbations on a two-point host. -/

namespace Theta
noncomputable section

/-- The two blocks have equal weight. Both diagonal entries are high. -/
structure Probe where
  ρ : ℝ
  ε : ℝ
  lo : 0 ≤ ε
  left : ε ≤ ρ
  right : ρ + ε ≤ 1

def block (B : Probe) : Host Bool where
  w x y := if x = y then B.ρ + B.ε else B.ρ - B.ε
  symm x y := by cases x <;> cases y <;> rfl
  lo x y := by split <;> linarith [B.lo, B.left]
  hi x y := by split <;> linarith [B.lo, B.right]

def corner (x : Bool) : ℝ := if x then 1 else 0

theorem block_density (B : Probe) : p (block B) = B.ρ := by
  norm_num [p, deg, block, avg, Fintype.sum_bool]

theorem block_cut (B : Probe) : cut (block B) corner corner = B.ε / 4 := by
  rw [cut, block_density]
  norm_num [corner, step, block, avg, Fintype.sum_bool]
  ring

theorem block_path (B : Probe) (n : ℕ) (x y : Bool) :
    path (block B) n x y =
      if x = y then B.ρ ^ (n + 1) + B.ε ^ (n + 1)
      else B.ρ ^ (n + 1) - B.ε ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp [path, walk, block]
  | succ n ih =>
    change step (block B) (fun z => path (block B) n z y) x = _
    unfold step
    simp only [ih]
    cases x <;> cases y <;> norm_num [block, avg, Fintype.sum_bool, pow_succ] <;> ring

/-- Even and odd parity parts of the product of branch factors. -/
def evenPart (B : Probe) (L : List ℕ) : ℝ :=
  ((L.map fun k => B.ρ ^ k + B.ε ^ k).prod +
    (L.map fun k => B.ρ ^ k - B.ε ^ k).prod) / 2

def oddPart (B : Probe) (L : List ℕ) : ℝ :=
  ((L.map fun k => B.ρ ^ k + B.ε ^ k).prod -
    (L.map fun k => B.ρ ^ k - B.ε ^ k).prod) / 2

theorem block_theta (B : Probe) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) :
    theta (block B) L = evenPart B L := by
  have hd (x : Bool) : (L.map fun k => path (block B) (k - 1) x x) =
      (L.map fun k => B.ρ ^ k + B.ε ^ k) := by
    apply List.map_congr_left
    intro k hk
    simp [block_path, Nat.sub_add_cancel (hL k hk)]
  have ho (x y : Bool) (hxy : x ≠ y) : (L.map fun k => path (block B) (k - 1) x y) =
      (L.map fun k => B.ρ ^ k - B.ε ^ k) := by
    apply List.map_congr_left
    intro k hk
    simp [block_path, Nat.sub_add_cancel (hL k hk), hxy]
  norm_num [theta, avg, Fintype.sum_bool, hd, ho true false (by decide),
    ho false true (by decide), evenPart]
  ring

theorem even_cons (B : Probe) (k : ℕ) (L : List ℕ) :
    evenPart B (k :: L) = B.ρ ^ k * evenPart B L + B.ε ^ k * oddPart B L := by
  simp only [evenPart, oddPart, List.map_cons, List.prod_cons]
  ring

theorem odd_cons (B : Probe) (k : ℕ) (L : List ℕ) :
    oddPart B (k :: L) = B.ρ ^ k * oddPart B L + B.ε ^ k * evenPart B L := by
  simp only [evenPart, oddPart, List.map_cons, List.prod_cons]
  ring

theorem parity_bounds (B : Probe) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) :
    B.ρ ^ L.sum ≤ evenPart B L ∧ 0 ≤ oddPart B L ∧
    evenPart B L + oddPart B L ≤ 1 := by
  have hr : 0 ≤ B.ρ := B.lo.trans B.left
  have he := B.lo
  induction L with
  | nil => norm_num [evenPart, oddPart]
  | cons k L ih =>
    obtain ⟨hk, hL⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hb, ho, hu⟩ := ih hL
    have hn := (pow_nonneg hr L.sum).trans hb
    rw [even_cons, odd_cons, List.sum_cons, pow_add]
    refine ⟨(mul_le_mul_of_nonneg_left hb (pow_nonneg hr k)).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg he _) ho)), by positivity, ?_⟩
    have hs : B.ρ ^ k + B.ε ^ k ≤ 1 :=
      (add_le_add (pow_le_of_le_one hr (by linarith [B.right]) hk.ne')
        (pow_le_of_le_one he (by linarith [B.right]) hk.ne')).trans B.right
    nlinarith [mul_le_mul hs hu (add_nonneg hn ho) zero_le_one]

/-- The odd terms must choose at least one more branch, after a fixed branch n. -/
theorem odd_bound (B : Probe) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) (n g : ℕ)
    (hg : ∀ k ∈ L, g ≤ n + k) :
    B.ε ^ n * oddPart B L ≤ (L.length : ℝ) * B.ε ^ g := by
  have hr : 0 ≤ B.ρ := B.lo.trans B.left
  have he := B.lo
  induction L with
  | nil => simp [oddPart]
  | cons k L ih =>
    obtain ⟨_, hL⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hk, hg⟩ := List.forall_mem_cons.mp hg
    obtain ⟨hb, ho, hu⟩ := parity_bounds B L hL
    have hn := (pow_nonneg hr L.sum).trans hb
    have hr1 : B.ρ ^ k ≤ 1 :=
      pow_le_one₀ hr (by linarith [B.right])
    have he1 : B.ε ^ (n + k) ≤ B.ε ^ g :=
      pow_le_pow_of_le_one he (by linarith [B.right]) hk
    have h₁ := mul_le_mul hr1 (ih hL hg) (mul_nonneg (pow_nonneg he n) ho) zero_le_one
    have h₂ := mul_le_mul he1 (show evenPart B L ≤ 1 by linarith) hn (pow_nonneg he g)
    rw [odd_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [pow_add] at h₂
    linarith only [h₁, h₂]

theorem even_bound (B : Probe) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) (g : ℕ)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) :
    evenPart B L - B.ρ ^ L.sum ≤ (L.length.choose 2 : ℝ) * B.ε ^ g := by
  have hr : 0 ≤ B.ρ := B.lo.trans B.left
  induction L with
  | nil => norm_num [evenPart]
  | cons k L ih =>
    obtain ⟨_, hL⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hk, hg⟩ := List.pairwise_cons.mp hg
    have hr1 : B.ρ ^ k ≤ 1 := pow_le_one₀ hr (by linarith [B.lo, B.right])
    have h₁ := mul_le_mul hr1 (ih hL hg) (sub_nonneg.mpr (parity_bounds B L hL).1)
      zero_le_one
    have h₂ := odd_bound B L hL k g hk
    rw [even_cons, List.sum_cons, pow_add, List.length_cons, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.cast_add]
    linarith only [h₁, h₂]

/-- Every pair of branches contributes at least the term obtained by taking exactly
that pair in the perturbation. The two specified branches are listed first. -/
theorem block_lower (B : Probe) (a b : ℕ) (L : List ℕ)
    (hL : ∀ k ∈ a :: b :: L, 0 < k) :
    B.ρ ^ L.sum * B.ε ^ (a + b) ≤ theta (block B) (a :: b :: L) -
      p (block B) ^ (a :: b :: L).sum := by
  have hr : 0 ≤ B.ρ := B.lo.trans B.left
  have he := B.lo
  rw [block_theta B _ hL, block_density]
  obtain ⟨hb, ho, _⟩ := parity_bounds B L (by
    intro k hk
    exact hL k (by simp [hk]))
  rw [even_cons, even_cons, odd_cons, List.sum_cons, List.sum_cons, pow_add,
    pow_add, pow_add]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ B.ρ ^ a * B.ρ ^ b by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ B.ε ^ a * B.ε ^ b by positivity),
    mul_nonneg (show 0 ≤ B.ρ ^ a * B.ε ^ b by positivity) ho,
    mul_nonneg (show 0 ≤ B.ε ^ a * B.ρ ^ b by positivity) ho]

/-- A uniform upper bound charging each pair at the shortest allowed cycle length. -/
theorem block_upper (B : Probe) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) (g : ℕ)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) :
    theta (block B) L - p (block B) ^ L.sum ≤ (L.length.choose 2 : ℝ) * B.ε ^ g := by
  rw [block_theta B L hL, block_density]
  exact even_bound B L hL g hg

/-- For any prescribed radius, pick a probe that defeats a power below g. -/
theorem small_probe (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (g : ℕ) (q D r : ℝ) (hq : q < (g : ℝ)) (hD : 0 ≤ D) (hr : 0 < r) :
    ∃ B : Probe, B.ρ = ρ ∧ 0 < B.ε ∧ B.ε < r ∧ D * B.ε ^ g < (B.ε / 4) ^ q := by
  let t := (g : ℝ) - q
  have ht : 0 < t := sub_pos.mpr hq
  let M := D * (4 : ℝ) ^ q
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := (M + 1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  let ε := min (min ρ (1 - ρ)) (min (r / 2) (δ ^ t⁻¹))
  have he : 0 < ε := by unfold ε; have := sub_pos.mpr hρ1; positivity
  have hl : ε ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hu : ε ≤ 1 - ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hs : ε ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : ε ≤ δ ^ t⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨ρ, ε, he.le, hl, by linarith⟩, rfl, he, hs.trans_lt (by linarith), ?_⟩
  change D * ε ^ g < (ε / 4) ^ q
  have hk : M * ε ^ t < 1 := by
    have h := Real.rpow_le_rpow he.le hm ht.le
    rw [Real.rpow_inv_rpow hd.le ht.ne'] at h
    refine (mul_le_mul_of_nonneg_left h hM).trans_lt ?_
    exact (mul_inv_lt_iff₀ (show 0 < M + 1 by positivity)).mpr (by linarith)
  have heq : ε ^ g = ε ^ q * ε ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_add he, show q + t = (g : ℝ) by unfold t; ring]
  rw [Real.div_rpow he.le (by norm_num) q, lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) q),
    heq]
  unfold M at hk
  linarith only [mul_lt_mul_of_pos_left hk (Real.rpow_pos_of_pos he q)]

theorem theta_sharp_local (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (q C r : ℝ) (hq : q < (g : ℝ)) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ W : Host Bool, p W = ρ ∧ (∀ x y, |W.w x y - ρ| < r) ∧ 0 < cut W corner corner ∧
      C * (theta W L - p W ^ L.sum) < |cut W corner corner| ^ q := by
  obtain ⟨B, hb, he, hsmall, h⟩ := small_probe ρ hρ hρ1 g q
    (C * (L.length.choose 2 : ℝ)) r hq (by positivity) hr
  refine ⟨block B, (block_density B).trans hb, ?_, ?_, ?_⟩
  · intro x y
    rw [← hb]
    by_cases hxy : x = y
    · simpa [block, hxy, abs_of_pos he] using hsmall
    · simpa [block, hxy, sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
        abs_of_pos he] using hsmall
  · rw [block_cut]
    positivity
  · rw [block_cut, abs_of_pos (by positivity)]
    rw [mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left (block_upper B L hL g hg) hC).trans_lt h

/-- Even at fixed interior density, no real power below the pair-sum lower bound
can control this single rectangle by a constant times the excess. -/
theorem theta_sharp (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (q C : ℝ) (hq : q < (g : ℝ)) (hC : 0 ≤ C) :
    ∃ W : Host Bool, p W = ρ ∧ 0 < cut W corner corner ∧
      C * (theta W L - p W ^ L.sum) < |cut W corner corner| ^ q := by
  obtain ⟨W, hw, _, hcut, h⟩ := theta_sharp_local ρ hρ hρ1 L hL g hg q C 1 hq hC zero_lt_one
  exact ⟨W, hw, hcut, h⟩

/-- The number of positions that complete the branch n to total length g. -/
def partners (g n : ℕ) (L : List ℕ) := L.countP fun k => n + k == g

/-- Number of unordered pairs of distinct positions whose lengths sum to g. -/
def pairCount (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: L => pairCount g L + partners g n L

theorem partners_zero {g n : ℕ} {L : List ℕ} (h : n + L.sum < g) :
    partners g n L = 0 := by
  apply List.countP_eq_zero.mpr
  intro k hk
  have := List.le_sum_of_mem hk
  simp only [beq_iff_eq]
  omega

theorem pairCount_zero {g : ℕ} {L : List ℕ} (h : L.sum < g) :
    pairCount g L = 0 := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    rw [List.sum_cons] at h
    rw [pairCount, partners_zero h, ih (by omega), Nat.add_zero]

theorem pairCount_pos_iff (g : ℕ) (L : List ℕ) :
    0 < pairCount g L ↔ ¬L.Pairwise (fun a b => a + b ≠ g) := by
  induction L with
  | nil => simp [pairCount]
  | cons n L ih =>
    rw [pairCount, Nat.add_pos_iff_pos_or_pos, ih, List.pairwise_cons]
    simp only [partners, List.countP_pos_iff, beq_iff_eq]
    constructor
    · rintro (h | ⟨k, hk, he⟩) hpair
      · exact h hpair.2
      · exact hpair.1 k hk he
    · intro h
      by_cases htail : L.Pairwise (fun a b => a + b ≠ g)
      · right
        by_contra he
        exact h ⟨fun k hk heq => he ⟨k, hk, heq⟩, htail⟩
      · exact Or.inl htail

/-- The active g edges contribute ε, the remaining s - g edges contribute ρ. -/
def leading (B : Probe) (g s N : ℕ) : ℝ := N * B.ρ ^ (s - g) * B.ε ^ g

theorem leading_add (B : Probe) (g s N M : ℕ) :
    leading B g s (N + M) = leading B g s N + leading B g s M := by
  simp only [leading, Nat.cast_add, add_mul]

theorem leading_shift (B : Probe) (g k s N : ℕ) (h : s < g → N = 0) :
    leading B g (k + s) N = B.ρ ^ k * leading B g s N := by
  by_cases hs : s < g
  · simp [leading, h hs]
  unfold leading
  rw [Nat.add_sub_assoc (le_of_not_gt hs), pow_add]
  ring

theorem leading_partners (B : Probe) (g n k : ℕ) (L : List ℕ) :
    leading B g (n + (k :: L).sum) (partners g n (k :: L)) =
      B.ρ ^ k * leading B g (n + L.sum) (partners g n L) +
      if n + k = g then B.ε ^ g * B.ρ ^ L.sum else 0 := by
  have hc : partners g n (k :: L) = partners g n L + if n + k = g then 1 else 0 := by
    simp [partners, List.countP_cons]
  rw [List.sum_cons, hc, leading_add, add_left_comm n k,
    leading_shift B g k (n + L.sum) (partners g n L) partners_zero]
  by_cases he : n + k = g
  · simp only [he, ite_true, leading, show k + (n + L.sum) - g = L.sum by omega,
      Nat.cast_one]
    ring
  · simp [he, leading]

theorem leading_pairs (B : Probe) (g n : ℕ) (L : List ℕ) :
    leading B g (n :: L).sum (pairCount g (n :: L)) =
      B.ρ ^ n * leading B g L.sum (pairCount g L) +
      leading B g (n + L.sum) (partners g n L) := by
  rw [List.sum_cons, pairCount, leading_add, leading_shift B g n _ _ pairCount_zero]

/-- Include both specified positions n and k. Larger even subsets pay at least
one extra power of ε. -/
theorem pair_residual (B : Probe) (g n k : ℕ) (L : List ℕ) (hL : ∀ j ∈ L, 0 < j)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) (hn : 0 < n) (hk : g ≤ n + k) :
    let d := B.ε ^ (n + k) * evenPart B L - if n + k = g then B.ε ^ g * B.ρ ^ L.sum else 0
    0 ≤ d ∧ d ≤ (1 + (L.length.choose 2 : ℝ)) * B.ε ^ (g + 1) := by
  have he := B.lo
  have hr := he.trans B.left
  have he1 : B.ε ≤ 1 := by linarith [B.right]
  obtain ⟨hb, ho, hu⟩ := parity_bounds B L hL
  dsimp only
  by_cases heq : n + k = g
  · simp only [heq, ite_true, ← mul_sub]
    constructor
    · exact mul_nonneg (pow_nonneg he _) (sub_nonneg.mpr hb)
    have hh := mul_le_mul_of_nonneg_left (even_bound B L hL g hg) (pow_nonneg he g)
    have hp := pow_le_pow_of_le_one he he1 (show g + 1 ≤ g + g by omega)
    rw [pow_add B.ε g g] at hp
    linarith only [hh, mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (L.length.choose 2 : ℝ) by positivity), pow_nonneg he (g + 1)]
  · simp only [heq, ↓reduceIte, sub_zero]
    have hn := (pow_nonneg hr L.sum).trans hb
    refine ⟨mul_nonneg (pow_nonneg he _) hn, ?_⟩
    have hp := pow_le_pow_of_le_one he he1 (show g + 1 ≤ n + k by omega)
    have h := mul_le_mul hp (show evenPart B L ≤ 1 by linarith) hn (pow_nonneg he (g + 1))
    linarith only [h, mul_nonneg (show 0 ≤ (L.length.choose 2 : ℝ) by positivity)
      (pow_nonneg he (g + 1))]

theorem odd_residual (B : Probe) (g n : ℕ) (L : List ℕ) (hL : ∀ j ∈ L, 0 < j)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) (hn : 0 < n) (hk : ∀ k ∈ L, g ≤ n + k) :
    let d := B.ε ^ n * oddPart B L - leading B g (n + L.sum) (partners g n L)
    0 ≤ d ∧ d ≤ ((L.length : ℝ) + L.length.choose 3) * B.ε ^ (g + 1) := by
  have hr := B.lo.trans B.left
  induction L with
  | nil => simp [oddPart, leading, partners]
  | cons k L ih =>
    obtain ⟨_, hL⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hk, htail⟩ := List.forall_mem_cons.mp hk
    have hg := (List.pairwise_cons.mp hg).2
    obtain ⟨lo, hi⟩ := ih hL hg htail
    obtain ⟨lp, hp⟩ := pair_residual B g n k L hL hg hn hk
    have hr1 : B.ρ ^ k ≤ 1 := pow_le_one₀ hr (by linarith [B.lo, B.right])
    have h₁ := mul_nonneg (pow_nonneg hr k) lo
    have h₂ := (mul_le_of_le_one_left lo hr1).trans hi
    rw [pow_add] at lp hp
    dsimp only
    rw [odd_cons, leading_partners, List.length_cons, Nat.choose_succ_succ _ 2]
    simp only [Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [h₁, lp]
    · linarith only [h₂, hp]

/-- Extract all terms at the pair-sum threshold. Pascal's identity counts the
possible first two or first four selected positions in the remainder. -/
theorem even_residual (B : Probe) (g : ℕ) (L : List ℕ) (hL : ∀ j ∈ L, 0 < j)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) :
    let d := evenPart B L - B.ρ ^ L.sum - leading B g L.sum (pairCount g L)
    0 ≤ d ∧ d ≤ ((L.length.choose 2 : ℝ) + L.length.choose 4) * B.ε ^ (g + 1) := by
  have hr := B.lo.trans B.left
  induction L with
  | nil => norm_num [evenPart, leading, pairCount]
  | cons n L ih =>
    obtain ⟨hn, hL⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hk, hg⟩ := List.pairwise_cons.mp hg
    obtain ⟨lo, hi⟩ := ih hL hg
    obtain ⟨lp, hp⟩ := odd_residual B g n L hL hg hn hk
    have hr1 : B.ρ ^ n ≤ 1 := pow_le_one₀ hr (by linarith [B.lo, B.right])
    have h₁ := mul_nonneg (pow_nonneg hr n) lo
    have h₂ := (mul_le_of_le_one_left lo hr1).trans hi
    dsimp only
    rw [even_cons, leading_pairs, List.sum_cons, pow_add, List.length_cons,
      Nat.choose_succ_succ _ 1, Nat.choose_succ_succ _ 3, Nat.choose_one_right]
    simp only [Nat.cast_add]
    constructor
    · linarith only [h₁, lp]
    · linarith only [h₂, hp]

/-- An explicit one-sided remainder estimate with the exact leading coefficient
for a shortest pair sum g. Equal length branches are counted with multiplicity. -/
theorem block_expansion (B : Probe) (g : ℕ) (L : List ℕ) (hL : ∀ j ∈ L, 0 < j)
    (hg : L.Pairwise (fun a b => g ≤ a + b)) :
    let d := theta (block B) L - p (block B) ^ L.sum -
      (pairCount g L : ℝ) * B.ρ ^ (L.sum - g) * B.ε ^ g
    0 ≤ d ∧ d ≤ ((L.length.choose 2 : ℝ) + L.length.choose 4) * B.ε ^ (g + 1) := by
  rw [block_theta B L hL, block_density]
  exact even_residual B g L hL hg

def signTest (x : Bool) : ℝ := if x then 1 else -1

theorem block_regular (B : Probe) (x : Bool) : deg (block B) x = B.ρ := by
  cases x <;> norm_num [deg, block, avg, Fintype.sum_bool]

theorem sign_unit : energy signTest = 1 := by
  norm_num [energy, avg, signTest, Fintype.sum_bool]

theorem sign_response (B : Probe) :
    energy (fun x => step (block B) signTest x - p (block B) * avg signTest) = B.ε ^ 2 := by
  rw [block_density]
  norm_num [energy, avg, signTest, step, block, Fintype.sum_bool]
  ring

/-- A coefficient strictly larger than the shortest-pair coefficient fails even
on regular hosts with two points arbitrarily close to the constant host. -/
theorem regular_obstruction_local (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (heven : Even g) (C : ℝ) (hC : (pairCount g L : ℝ) * ρ ^ (L.sum - g) < C)
    (r : ℝ) (hr : 0 < r) :
    ∃ B : Probe, B.ρ = ρ ∧ 0 < B.ε ∧ B.ε < r ∧ theta (block B) L - ρ ^ L.sum <
      C * energy (fun x => step (block B) signTest x - p (block B) * avg signTest) ^ (g / 2) := by
  let A := (pairCount g L : ℝ) * ρ ^ (L.sum - g)
  let D := (L.length.choose 2 : ℝ) + L.length.choose 4
  have hD : 0 ≤ D := by unfold D; positivity
  have ha : 0 < C - A := sub_pos.mpr hC
  have hd : 0 < D + 1 := by positivity
  obtain ⟨B, hb, he, hs, _⟩ := small_probe ρ hρ hρ1 1 0 0 (min r ((C - A) / (D + 1)))
    (by norm_num) le_rfl (by positivity)
  obtain ⟨hr', ht⟩ := lt_min_iff.mp hs
  have hde : D * B.ε < C - A := by linarith only [he, (lt_div_iff₀ hd).mp ht]
  refine ⟨B, hb, he, hr', ?_⟩
  rw [sign_response, ← pow_mul, Nat.two_mul_div_two_of_even heven]
  have h := (block_expansion B g L hL hg).2
  rw [block_density, hb, pow_succ] at h
  change theta (block B) L - ρ ^ L.sum - A * B.ε ^ g ≤ D * (B.ε ^ g * B.ε) at h
  linarith only [h, mul_lt_mul_of_pos_right hde (pow_pos he g)]

theorem regular_obstruction (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (heven : Even g) (C : ℝ) (hC : (pairCount g L : ℝ) * ρ ^ (L.sum - g) < C) :
    ∃ (W : Host Bool) (f : Bool → ℝ), p W = ρ ∧ (∀ x, deg W x = ρ) ∧ energy f = 1 ∧
      theta W L - ρ ^ L.sum < C * energy (fun x => step W f x - p W * avg f) ^ (g / 2) := by
  obtain ⟨B, hb, _, _, h⟩ := regular_obstruction_local ρ hρ hρ1 L hL g hg heven C hC 1 zero_lt_one
  exact ⟨block B, signTest, (block_density B).trans hb, fun x => (block_regular B x).trans hb,
    sign_unit, h⟩

theorem partners_double (g n : ℕ) (L : List ℕ) :
    partners (2 * g) (2 * n) (L.map fun k => 2 * k) = partners g n L := by
  unfold partners
  induction L with
  | nil => rfl
  | cons k L ih =>
    have h : 2 * n + 2 * k = 2 * g ↔ n + k = g := by omega
    simp only [List.map_cons, List.countP_cons, beq_iff_eq, h, ih]

theorem pairCount_double (g : ℕ) (L : List ℕ) :
    pairCount (2 * g) (L.map fun k => 2 * k) = pairCount g L := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    rw [List.map_cons, pairCount, pairCount, ih, partners_double]

theorem regular_even_probe (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (C : ℝ) (hC : (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) < C)
    (r : ℝ) (hr : 0 < r) :
    ∃ B : Probe, B.ρ = ρ ∧ 0 < B.ε ∧ B.ε < r ∧
      theta (block B) (L.map fun k => 2 * k) - ρ ^ (2 * L.sum) < C * B.ε ^ (2 * g) := by
  have hd : ∀ k ∈ L.map (fun j => 2 * j), 0 < k :=
    List.forall_mem_map.mpr fun j hj => Nat.mul_pos (by decide) (hL j hj)
  have hp : (L.map (fun j => 2 * j)).Pairwise (fun a b => 2 * g ≤ a + b) :=
    List.pairwise_map.mpr (hg.imp (by intro a b hab; omega))
  have hs : (L.map (fun j => 2 * j)).sum = 2 * L.sum := by
    simpa using List.sum_map_mul_left L id 2
  have hh := regular_obstruction_local ρ hρ hρ1 _ hd (2 * g) hp (even_two_mul g) C
  rw [pairCount_double, hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    ← Nat.mul_sub_left_distrib] at hh
  obtain ⟨B, hb, he, hs', h⟩ := hh hC r hr
  rw [sign_response, ← pow_mul] at h
  exact ⟨B, hb, he, hs', h⟩

theorem regular_obstruction_even (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (C : ℝ) (hC : (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) < C) :
    ∃ (W : Host Bool) (f : Bool → ℝ), p W = ρ ∧ (∀ x, deg W x = ρ) ∧ energy f = 1 ∧
      theta W (L.map fun k => 2 * k) - ρ ^ (2 * L.sum) <
        C * energy (fun x => step W f x - p W * avg f) ^ g := by
  obtain ⟨B, hb, _, _, h⟩ := regular_even_probe ρ hρ hρ1 L hL g hg C hC 1 zero_lt_one
  refine ⟨block B, signTest, (block_density B).trans hb, fun x => (block_regular B x).trans hb,
    sign_unit, ?_⟩
  rw [sign_response, ← pow_mul]
  exact h

end
end Theta
