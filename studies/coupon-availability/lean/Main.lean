import Shocks
import Symmetry

/-! Sharp constants for policy comparison and recovery, and the shortest
horizon sufficient for tests starting from the empty collection. -/

namespace Coupons
open Finset
noncomputable section

variable {I : Type} [Fintype I] (r : Rate I)

/-- The worst greedy rule encounters one additional potential duplicate
after each successful round. -/
theorem hot_step (n k : ℕ) : curve r true (n + 1) k =
    (1 - k * r.δ) * curve r true n (k+1) := by
  rw [curve, show true.toNat = 1 from rfl]
  ring

theorem hot_product (n k : ℕ) : curve r true n k =
    ∏ t ∈ range n, (1 - ((k + t : ℕ) : ℝ) * r.δ) := by
  induction n generalizing k with
  | zero => simp [curve]
  | succ n ih =>
    rw [hot_step, ih, prod_range_succ', Nat.add_zero, mul_comm]
    apply congrArg (· * _)
    apply prod_congr rfl
    intro i _
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem hot_upper (n k : ℕ) (hk : k + n ≤ Fintype.card I) :
    let d := (n : ℝ) * k + (n.choose 2 : ℝ)
    curve r true n k ≤ 1 - d * r.δ + d ^ 2 * r.δ ^ 2 := by
  induction n generalizing k with
  | zero => simp [curve]
  | succ n ih =>
    let d := (n : ℝ) * (k+1 : ℕ) + (n.choose 2 : ℝ)
    have hd : 0 ≤ d := by unfold d; positivity
    have hδ := r.lo
    have hk' : (k : ℝ) * r.δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k ≤ Fintype.card I)) hδ).trans r.hi
    have h := mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (sub_nonneg.mpr hk')
    dsimp only
    rw [hot_step, show ((n+1:ℕ) : ℝ) * k + ((n+1).choose 2 : ℝ) = d + k by
      unfold d
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring]
    change (1 - (k : ℝ) * r.δ) * curve r true n (k+1) ≤ _
    have h' : (1 - k * r.δ) * curve r true n (k+1) ≤
        (1 - k * r.δ) * (1 - d * r.δ + d ^ 2 * r.δ ^ 2) := h
    linarith only [h', show 0 ≤ ((k:ℝ) * d + (k:ℝ) ^ 2) * r.δ ^ 2 by positivity,
      show 0 ≤ (k:ℝ) * d ^ 2 * r.δ ^ 3 by positivity]

/-- For the best rule a repeat requires a pair of singleton shocks, unless
a singleton type was already present at the start. -/
theorem cold_lower (n k : ℕ) (hk : k + n ≤ Fintype.card I) :
    1 - n * (k:ℝ) * r.δ - (n.choose 2 : ℝ) * Fintype.card I * r.δ ^ 2 ≤
      curve r false n k := by
  induction n generalizing k with
  | zero => simp [curve]
  | succ n ih =>
    have hδ := r.lo
    have hk' : (k : ℝ) ≤ Fintype.card I := Nat.cast_le.mpr (by omega)
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih k (by omega)) (sub_nonneg.mpr r.hi))
      (mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (mul_nonneg (sub_nonneg.mpr hk') hδ))
    rw [curve, show false.toNat = 0 from rfl, Nat.add_zero, Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast at h ⊢
    simp only [Nat.add_zero]
    linarith only [h,
      show 0 ≤ (n:ℝ) * ((k:ℝ)^2 + k) * r.δ ^ 2 by positivity,
      show 0 ≤ (k:ℝ) * (n.choose 2 : ℝ) * Fintype.card I * r.δ ^ 3 by positivity]

def lossConstant (n N : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * N + (n.choose 2 : ℝ) ^ 2

theorem curve_gap (n : ℕ) (hn : n ≤ Fintype.card I) :
    (n.choose 2 : ℝ) * r.δ - lossConstant n (Fintype.card I) * r.δ ^ 2 ≤
      curve r false n 0 - curve r true n 0 := by
  have hu := hot_upper r n 0 (by omega)
  have hl := cold_lower r n 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hu hl
  unfold lossConstant
  linarith only [hu, hl]

variable [Nonempty I] [DecidableEq I]

theorem empty_curve (b : Bool) (n : ℕ) (hn : n ≤ Fintype.card I) :
    play (shocks r) (target _ 1 n) (prefer r b) n (fun _ => 0) [] [] = curve r b n 0 := by
  rw [prefer_curve r b n n hn _ _ _ (by simp [cap])]
  simp [count]

theorem shock_gap (n : ℕ) (hn : n ≤ Fintype.card I) :
    (n.choose 2 : ℝ) * r.δ - lossConstant n (Fintype.card I) * r.δ ^ 2 ≤
      play (shocks r) (target _ 1 n) (prefer r false) n (fun _ => 0) [] [] -
      play (shocks r) (target _ 1 n) (prefer r true) n (fun _ => 0) [] [] := by
  rw [empty_curve r _ _ hn, empty_curve r _ _ hn]
  exact curve_gap r n hn

/-- The horizon constant cannot be reduced even locally in the test error.
The alphabet and the target are fixed while the singleton rate decreases. -/
theorem small_shocks (n : ℕ) (C η : ℝ) (hc : C < (n.choose 2 : ℝ)) (hη : 0 < η) :
    ∃ r : Rate (Fin (n+1)), 0 < r.δ ∧ r.δ < η ∧ TwoRound (shocks r) r.δ ∧
      play (shocks r) (target _ 1 n) (prefer r true) n (fun _ => 0) [] [] + C * r.δ <
      play (shocks r) (target _ 1 n) (prefer r false) n (fun _ => 0) [] [] := by
  let N := Fintype.card (Fin (n+1))
  let d := lossConstant n N
  let b := (n.choose 2 : ℝ) - C
  have hd : 0 ≤ d := by unfold d lossConstant; positivity
  have hb : 0 < b := sub_pos.mpr hc
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ := min (η / 2) (min (1 / N : ℝ) (b / (d + 1)))
  have hp : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ η / 2 := min_le_left _ _
  have h₂ : δ ≤ 1 / (N:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ b / (d + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have ht : (N:ℝ) * δ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hN).mp h₂
  have hu : d * δ < b := by linarith only [hp, (le_div_iff₀ (by positivity : 0 < d + 1)).mp h₃]
  let r : Rate (Fin (n+1)) := ⟨δ, hp.le, ht⟩
  refine ⟨r, hp, h₁.trans_lt (by linarith), shock_test r, ?_⟩
  have hl : C * r.δ < (n.choose 2 : ℝ) * r.δ - lossConstant n N * r.δ ^ 2 := by
    change C * δ < (n.choose 2 : ℝ) * δ - d * δ ^ 2
    unfold b at hu
    linarith only [mul_lt_mul_of_pos_right hu hp]
  have hh := hl.trans_le (shock_gap r n (by simp))
  linarith only [hh]

/-- A constant valid for all path prizes and all competitors. -/
def RegretFactor (n : ℕ) (C : ℝ) :=
  ∀ {α Ω : Type} [Fintype α] [Fintype Ω] [DecidableEq α] (L : Law α Ω) (ε : ℝ),
    0 ≤ ε → TwoRound L ε → ∀ (U : Prize α) (x : Stock α) (P G : Plan L),
      Greedy G → play L U P n x [] [] ≤ play L U G n x [] [] + C * ε

/-- A local test with just one payoff and two greedy tie rules. -/
def NoveltyFactor (n : ℕ) (C η : ℝ) :=
  ∀ {α Ω : Type} [Fintype α] [Fintype Ω] [DecidableEq α] (L : Law α Ω) (ε : ℝ),
    0 < ε → ε < η → TwoRound L ε → ∀ P G : Plan L, Greedy P → Greedy G →
      play L (target α 1 n) P n (fun _ => 0) [] [] ≤
        play L (target α 1 n) G n (fun _ => 0) [] [] + C * ε

theorem factor_restrict (n : ℕ) (C η : ℝ) (h : RegretFactor n C) : NoveltyFactor n C η := by
  intro α Ω _ _ _ L ε he _ ht P G _ hg
  exact h L ε he.le ht _ _ P G hg

theorem novelty_necessary (n : ℕ) (C η : ℝ) (hη : 0 < η) (h : NoveltyFactor n C η) :
    (n.choose 2 : ℝ) ≤ C := by
  by_contra! hc
  obtain ⟨r, hp, hu, ht, hgap⟩ := small_shocks n C η hc hη
  exact hgap.not_ge (h (shocks r) _ hp hu ht _ _ (prefer_greedy r false) (prefer_greedy r true))

theorem sharp_regret (n : ℕ) (C : ℝ) : RegretFactor n C ↔ (n.choose 2 : ℝ) ≤ C := by
  constructor
  · intro h
    exact novelty_necessary n C 1 zero_lt_one (factor_restrict n C 1 h)
  · intro hc α Ω _ _ _ L ε he ht U x P G hg
    exact (tested_regret L ε he ht U P G hg n x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hc he) _)

theorem sharp_novelty (n : ℕ) (C η : ℝ) (hη : 0 < η) :
    NoveltyFactor n C η ↔ (n.choose 2 : ℝ) ≤ C :=
  ⟨novelty_necessary n C η hη, fun h => factor_restrict n C η ((sharp_regret n C).mpr h)⟩

variable {α : Type} [Fintype α] [DecidableEq α]

def RecoveryFactor (i j : α) (R : Finset α) (C : ℝ) :=
  ∀ {Ω : Type} [Fintype Ω] (L : Law α Ω) (ε : ℝ),
    0 ≤ ε → TwoRound L ε → Linked L i j → variation L i j R ≤ C * ε

theorem sharp_recovery (i j : α) (hij : i ≠ j) (R : Finset α)
    (hi : i ∉ R) (hj : j ∉ R) (C : ℝ) : RecoveryFactor i j R C ↔ 3 ^ R.card ≤ C := by
  constructor
  · intro h
    have he := one_div_pos.mpr (normalizer_pos i)
    have hs := h (alternating i) _ he.le (alternating_test i) (alternating_linked i i j)
    rwa [alternating_variation i j hij R hi hj, mul_le_mul_iff_left₀ he] at hs
  · intro hc Ω _ L ε he ht hl
    have h := (controlled_iff L ε he).mpr ((two_round_iff L ε he).mp ht)
    exact (variation_bound L ε h i j hl R hi hj).trans (mul_le_mul_of_nonneg_right hc he)


/-! ## Experiments starting with no coupons -/

variable {Ω : Type} [Fintype Ω] (L : Law α Ω)

/-- Only compare greedy rules, only from zero stock, only for the event
that all retained coupons have distinct types. -/
def FromZero (K : ℕ) := ∀ n ≤ K, ∀ P Q : Plan L, Greedy P → Greedy Q →
  play L (target α 1 n) P n (fun _ => 0) [] [] =
    play L (target α 1 n) Q n (fun _ => 0) [] []

/-- Give i priority on a, then run P conditional on having seen a first. -/
def branch (a : Ω) (i : α) (P : Plan L) : Plan L := by
  classical
  exact {
    pick := fun w x b => match w.reverse with
      | [] => (priority L a i).pick [] x b
      | c :: v => if c = a then P.pick v.reverse x b else firstMin L x b
    legal := by
      intro w x b
      split
      · exact (priority L a i).legal [] x b
      · split
        · exact P.legal _ x b
        · exact (firstMin_spec L x b).1
  }

omit [Fintype α] [DecidableEq α] in
theorem branch_greedy (a : Ω) (i : α) (P : Plan L) (hp : Greedy P) :
    Greedy (branch L a i P) := by
  classical
  intro w x b j hj
  simp only [branch]
  split
  · exact priority_greedy L a i [] x b j hj
  · split
    · exact hp _ x b j hj
    · exact (firstMin_spec L x b).2 _ hj

theorem after_branch (a b : Ω) (i : α) (P : Plan L) (n T : ℕ) (x : Stock α)
    (h k : Record) (w : List Ω) [DecidableEq Ω] :
    play L (target α 1 T) (branch L a i P) n x h (w ++ [b]) =
      play L (target α 1 T) (if b = a then P else defaultPlan L) n x k w := by
  classical
  induction n generalizing w x h k with
  | zero => rfl
  | succ n ih =>
    rw [play, play]
    apply congrArg (mean L)
    funext c
    have he : (branch L a i P).pick (w ++ [b]) x c =
        (if b = a then P else defaultPlan L).pick w x c := by
      by_cases hb : b = a <;> simp [branch, hb, defaultPlan]
    rw [he, ← List.cons_append]
    apply ih

def AtStock (K : ℕ) (x : Stock α) := ∀ n, cap x 1 + n ≤ K →
    ∀ P Q : Plan L, Greedy P → Greedy Q →
      play L (target α 1 (cap x 1 + n)) P n x [] [] =
        play L (target α 1 (cap x 1 + n)) Q n x [] []

theorem isolate (K : ℕ) (x : Stock α) (hx : AtStock L K x)
    (a : Ω) (ha : 0 < L.prob a) (i : α) (hi : i ∈ L.menu a) (hz : x i = 0) :
    AtStock L K (takeOne x i) := by
  classical
  intro n hn P Q hp hq
  have he := cap_take x i 1
  rw [ite_eq_left (by omega)] at he
  have hT : cap x 1 + (n+1) = cap (takeOne x i) 1 + n := by omega
  have h := hx (n+1) (by omega) _ _ (branch_greedy L a i P hp) (branch_greedy L a i Q hq)
  rw [hT, play, play, mean, mean, ← sub_eq_zero, ← sum_sub_distrib, sum_eq_single a] at h
  · have hl : Least L x a i := ⟨hi, fun _ _ => hz ▸ Nat.zero_le _⟩
    have pick (R : Plan L) : (branch L a i R).pick [] x a = i := by
      simp [branch, priority, hl]
    have hx' (R : Plan L) := after_branch L a a i R n (cap (takeOne x i) 1 + n)
      (takeOne x i) [cap x] [] []
    simp only [List.nil_append, ite_true] at hx'
    rw [pick, pick, hx', hx'] at h
    exact mul_left_cancel₀ ha.ne' (sub_eq_zero.mp h)
  · intro b _ hb
    have pick (R : Plan L) : (branch L a i R).pick [] x b = firstMin L x b := by
      simp [branch, priority, hb]
    have hx' (R : Plan L) := after_branch L a b i R n (cap (takeOne x i) 1 + n)
      (takeOne x (firstMin L x b)) [cap x] [] []
    simp only [List.nil_append, ite_eq_right hb] at hx'
    rw [pick, pick, hx', hx', sub_self]
  · simp

theorem cover (K : ℕ) (hz : FromZero L K) (A : Finset α)
    (ha : ∀ i ∈ A, Linked L i i) : AtStock L K (missing Aᶜ) := by
  induction A using Finset.induction_on with
  | empty =>
    have h0 : missing (∅ : Finset α)ᶜ = fun _ => 0 := by ext; simp [missing]
    rw [h0]
    intro n hn
    simpa [cap] using hz n (by simpa [cap] using hn)
  | @insert i A hi ih =>
    obtain ⟨a, hp, hmem, _⟩ := ha i (mem_insert_self _ _)
    have he : missing (insert i A)ᶜ = takeOne (missing Aᶜ) i := by
      ext j
      by_cases hj : j = i <;> simp [missing, takeOne, hj, hi]
    rw [he]
    exact isolate L K _ (ih fun j hj => ha j (mem_insert_of_mem hj))
      a hp i hmem (by simp [missing, hi])

theorem cap_seen (A : Finset α) : cap (missing Aᶜ) 1 = A.card := by
  simp [cap, missing, apply_ite (fun x : ℕ => min x 1)]


/-- An experiment after reaching A recovers its subset sum. -/
theorem zero_contrast (K : ℕ) (hz : FromZero L K)
    (i j : α) (hl : Linked L i j) (A : Finset α) (hi : i ∉ A) (hj : j ∉ A)
    (ha : ∀ k ∈ A, Linked L k k) (hc : A.card + 2 ≤ K) :
    contrast L i j A = 0 := by
  obtain ⟨a, hp, hi', hj'⟩ := hl
  have hx := cover L K hz A ha 2 (by rwa [cap_seen])
    _ _ (priority_greedy L a i) (priority_greedy L a j)
  have ht := two_round_identity L a i j Aᶜ hi' hj' (mem_compl.mpr hi) (mem_compl.mpr hj)
  have he (u : α) : Aᶜ.erase u = (insert u A)ᶜ := by ext; simp
  unfold testPrize at ht
  rw [hx, sub_self, he, he] at ht
  rw [contrast_eq L i j A hi hj]
  exact sub_eq_zero.mpr (sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hp.ne')).symm

/-- Large and inaccessible sets require no observations. -/
def SizeCutoff (K : ℕ) := ∀ A : Finset α, 0 < mass L A → A ≠ univ → A.card < K

theorem proper_mass (K : ℕ) (hs : SizeCutoff L K) (A : Finset α) (i j : α) (hn : i ≠ j)
    (hi : i ∉ A) (hj : j ∉ A) (ha : 0 < mass L (insert i A)) :
    A.card + 2 ≤ K ∧ ∀ k ∈ A, Linked L k k := by
  have hne : insert i A ≠ univ := by
    intro he
    have h : j ∈ insert i A := he.symm ▸ mem_univ j
    simp [hj, Ne.symm hn] at h
  have hc := hs _ ha hne
  rw [card_insert_of_notMem hi] at hc
  exact ⟨by omega, fun _ hk => mass_link L ha (mem_insert_of_mem hk) (mem_insert_of_mem hk)⟩

theorem zero_atom (K : ℕ) (hs : SizeCutoff L K) (hz : FromZero L K)
    (i j : α) (hl : Linked L i j) (A : Finset α) (hi : i ∉ A) (hj : j ∉ A) :
    mass L (insert i A) = mass L (insert j A) := by
  by_cases hn : i = j
  · rw [hn]
  by_cases h : A.card + 2 ≤ K ∧ ∀ k ∈ A, Linked L k k
  · have ha := cube_bound A 0 (fun B => mass L (insert i B) - mass L (insert j B))
      (fun B hb => le_of_eq (abs_eq_zero.mpr (zero_contrast L K hz i j hl B
        (fun hi' => hi (hb hi')) (fun hj' => hj (hb hj'))
        (fun k hk => h.2 k (hb hk)) ((Nat.add_le_add_right (card_le_card hb) 2).trans h.1))))
    rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at ha
  · have h₁ := le_of_not_gt (mt (proper_mass L K hs A i j hn hi hj) h)
    have h₂ := le_of_not_gt (mt (proper_mass L K hs A j i (Ne.symm hn) hj hi) h)
    exact le_antisymm (h₁.trans (menu_nonnegative L _)) (h₂.trans (menu_nonnegative L _))

theorem from_zero_iff (K : ℕ) (hs : SizeCutoff L K) : FromZero L K ↔ Universal L := by
  constructor
  · intro hz
    rw [classification, symmetric_iff]
    intro i j hl A hi hj
    rw [contrast]
    apply le_of_eq
    rw [abs_eq_zero]
    apply sum_eq_zero
    intro B hb
    exact sub_eq_zero.mpr (zero_atom L K hs hz i j hl B
      (fun h => hi (mem_powerset.mp hb h)) (fun h => hj (mem_powerset.mp hb h)))
  · intro hu n _ P Q hp hq
    exact le_antisymm (hu _ _ _ P Q hq) (hu _ _ _ Q P hp)

theorem empty_classification : FromZero L (Fintype.card α) ↔ BlockUniform L := by
  rw [← block_classification, from_zero_iff]
  intro A _ ha
  simpa using card_lt_card (ssubset_univ_iff.mpr ha)


/-- If every menu is large enough, the novelty event is certain under any
greedy tie rule. Only the positive-probability menus matter. -/
theorem fresh_play (K : ℕ) (hs : ∀ a, 0 < L.prob a → K ≤ (L.menu a).card)
    (T : ℕ) (ht : T ≤ K) (P : Plan L) (hp : Greedy P) (n : ℕ)
    (x : Stock α) (h : Record) (w : List Ω) (hx : cap x 1 + n = T) :
    play L (target α 1 T) P n x h w = 1 := by
  induction n generalizing x h w with
  | zero => simp [play, target, ← hx]
  | succ n ih =>
    rw [play, ← mean_const L 1]
    have fresh (a : Ω) (ha : 0 < L.prob a) : x (P.pick w x a) < 1 := by
      by_contra! hf
      have hw : (L.menu a).card ≤ cap x 1 := by
        calc
          _ = ∑ i ∈ L.menu a, min (x i) 1 := by
            rw [sum_congr (s₂ := L.menu a) (g := fun _ => 1) rfl
              (fun j hj => min_eq_right (hf.trans (hp w x a j hj)))]
            simp
          _ ≤ cap x 1 := sum_le_sum_of_subset (subset_univ _)
      have := hs a ha
      omega
    apply le_antisymm
    · apply mean_mono
      intro a ha
      exact le_of_eq (ih _ _ _ (by rw [cap_take, ite_eq_left (fresh a ha)]; omega))
    · apply mean_mono
      intro a ha
      exact le_of_eq (ih _ _ _ (by rw [cap_take, ite_eq_left (fresh a ha)]; omega)).symm

theorem fresh_test (K : ℕ) (hs : ∀ a, 0 < L.prob a → K ≤ (L.menu a).card) :
    FromZero L K := by
  intro n hn P Q hp hq
  rw [fresh_play L K hs n hn P hp n _ _ _ (by simp [cap]),
      fresh_play L K hs n hn Q hq n _ _ _ (by simp [cap])]

def omitOne (i j : α) (hne : i ≠ j) : Law α Bool where
  menu b := if b then univ else univ.erase i
  available b := ⟨j, by cases b <;> simp [Ne.symm hne]⟩
  prob _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num

theorem short_tests_fail (i j : α) (hne : i ≠ j) (K : ℕ) (hk : K < Fintype.card α) :
    FromZero (omitOne i j hne) K ∧ ¬ Universal (omitOne i j hne) := by
  constructor
  · apply fresh_test
    intro b _
    cases b <;> simp [omitOne] <;> omega
  · rw [classification]
    intro hs
    have hl : Linked (omitOne i j hne) i j := ⟨true, by norm_num [omitOne],
      by simp [omitOne], by simp [omitOne]⟩
    have h := hs i j hl (univ.erase i)
    have he : flip i j (univ.erase i) = univ.erase j := flip_erase _ _ _ (mem_univ _) (mem_univ _)
    have hn (a : α) : (univ : Finset α) ≠ univ.erase a := by
      intro h'
      exact notMem_erase _ _ (h' ▸ mem_univ a)
    have hd : (univ : Finset α).erase i ≠ univ.erase j := by
      intro h'
      have hh : j ∈ univ.erase i := by simp [Ne.symm hne]
      rw [h'] at hh
      exact notMem_erase _ _ hh
    rw [he] at h
    norm_num [mass, mean, omitOne, hn, hd] at h

def HorizonSuffices (α : Type) [Fintype α] [DecidableEq α] (K : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] (D : Law α Ω), FromZero D K → Universal D

theorem sharp_horizon (i j : α) (hne : i ≠ j) (K : ℕ) :
    HorizonSuffices α K ↔ Fintype.card α ≤ K := by
  constructor
  · intro h
    by_contra! hk
    have hf := short_tests_fail i j hne K hk
    exact hf.2 (h _ hf.1)
  · intro hk Ω _ D hz
    rw [block_classification, ← empty_classification]
    exact fun n hn => hz n (hn.trans hk)

end
end Coupons
