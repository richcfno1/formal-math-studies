import Diagnosis
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Identifying the offer law. Subset sums measure exactly what a tied pair
can reveal. Inverting these sums can have much worse conditioning. -/

namespace Coupons
open Finset
noncomputable section

variable {α Ω : Type} [Fintype Ω] [DecidableEq α] (L : Law α Ω)

def mass (A : Finset α) := mean L fun w => if L.menu w = A then 1 else 0

def variation (i j : α) (R : Finset α) : ℝ :=
  ∑ B ∈ R.powerset, |mass L (insert i B) - mass L (insert j B)|

def contrast (i j : α) (A : Finset α) :=
  ∑ B ∈ A.powerset, (mass L (insert i B) - mass L (insert j B))

def Controlled (ε : ℝ) :=
  ∀ i j, Linked L i j → ∀ A : Finset α, i ∉ A → j ∉ A → |contrast L i j A| ≤ ε

theorem cube_bound (S : Finset α) (ε : ℝ) (f : Finset α → ℝ)
    (h : ∀ A ⊆ S, |∑ B ∈ A.powerset, f B| ≤ ε) : |f S| ≤ 2 ^ S.card * ε := by
  induction S using Finset.induction_on generalizing f ε with
  | empty => simpa using h ∅ (by simp)
  | @insert k S hk ih =>
    have hh (A : Finset α) (ha : A ⊆ S) :
        |∑ B ∈ A.powerset, f (insert k B)| ≤ 2 * ε := by
      have hm := h (insert k A) (insert_subset_insert k ha)
      rw [sum_powerset_insert (fun h => hk (ha h))] at hm
      have hn := h A (ha.trans (subset_insert _ _))
      rw [abs_le] at hm hn ⊢
      constructor <;> linarith
    rw [card_insert_of_notMem hk, pow_succ, mul_assoc]
    exact ih _ (fun B => f (insert k B)) hh

theorem atom_bound (ε : ℝ) (h : Controlled L ε) (i j : α) (hl : Linked L i j)
    (S : Finset α) (hi : i ∉ S) (hj : j ∉ S) :
    |mass L (insert i S) - mass L (insert j S)| ≤ 2 ^ S.card * ε := by
  exact cube_bound S ε (fun B => mass L (insert i B) - mass L (insert j B))
    (fun A ha => h i j hl A (fun hm => hi (ha hm)) (fun hm => hj (ha hm)))

omit [DecidableEq α] in
theorem weight_sum (x : ℝ) (S : Finset α) :
    (∑ B ∈ S.powerset, x ^ B.card) = (x + 1) ^ S.card := by
  simpa only [one_pow, mul_one] using sum_pow_mul_eq_add_pow x (1 : ℝ) S

theorem variation_bound (ε : ℝ) (h : Controlled L ε) (i j : α) (hl : Linked L i j)
    (R : Finset α) (hi : i ∉ R) (hj : j ∉ R) :
    variation L i j R ≤ 3 ^ R.card * ε := by
  calc
    _ ≤ ∑ S ∈ R.powerset, 2 ^ S.card * ε := by
      apply sum_le_sum
      intro S hS
      have hs := mem_powerset.mp hS
      exact atom_bound L ε h i j hl S (fun hm => hi (hs hm)) (fun hm => hj (hs hm))
    _ = _ := by rw [← sum_mul, weight_sum]; norm_num

variable [Fintype α]

theorem avoidance (A : Finset α) : (∑ B ∈ A.powerset, mass L B) = 1 - hit L Aᶜ := by
  rw [eq_sub_iff_add_eq, hit, mean]
  simp only [mass, mean]
  rw [sum_comm, ← sum_add_distrib]
  refine Eq.trans ?_ L.total
  apply sum_congr rfl
  intro w _
  rw [← mul_sum, sum_ite_eq, win]
  simp only [mem_powerset]
  by_cases hs : L.menu w ⊆ A
  · have hn : ¬(L.menu w ∩ Aᶜ).Nonempty := by
      rintro ⟨a, ha⟩
      exact (mem_compl.mp (mem_inter.mp ha).2) (hs (mem_inter.mp ha).1)
    simp [hs, hn]
  · have hp : (L.menu w ∩ Aᶜ).Nonempty := by
      by_contra h
      exact hs fun a ha => by
        by_contra hn
        exact h ⟨a, mem_inter.mpr ⟨ha, mem_compl.mpr hn⟩⟩
    simp [hs, hp]

theorem contrast_eq (i j : α) (A : Finset α) (hi : i ∉ A) (hj : j ∉ A) :
    contrast L i j A = hit L (insert j A)ᶜ - hit L (insert i A)ᶜ := by
  have h := avoidance L (insert i A)
  have h' := avoidance L (insert j A)
  rw [sum_powerset_insert hi] at h
  rw [sum_powerset_insert hj] at h'
  rw [contrast, sum_sub_distrib]
  linarith only [h, h']

theorem flip_comp (i j : α) (A : Finset α) : flip i j Aᶜ = (flip i j A)ᶜ := by
  ext k
  simp only [mem_flip, mem_compl]

theorem flip_insert (i j : α) (A : Finset α) (hi : i ∉ A) (hj : j ∉ A) :
    flip i j (insert i A) = insert j A := by
  ext k
  rw [mem_flip]
  by_cases he : i = j
  · subst j; simp
  by_cases hk : k = i
  · subst k; simp [hi, hj, he, Ne.symm he]
  by_cases hk' : k = j
  · subst k; simp
  rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  simp [hk, hk']

omit [DecidableEq α] [Fintype α] in
theorem linked_symm (i j : α) (h : Linked L i j) : Linked L j i := by
  obtain ⟨w, hw, hi, hj⟩ := h
  exact ⟨w, hw, hj, hi⟩

theorem controlled_iff (ε : ℝ) (he : 0 ≤ ε) : Controlled L ε ↔ Tolerance L ε := by
  constructor
  · intro hc i j hl A
    have hh (u v : α) (huv : Linked L u v) (hu : u ∉ A) (hv : v ∈ A) :
        hit L A ≤ hit L (flip u v A) + ε := by
      let B := Aᶜ.erase u
      have h₁ : u ∉ B := notMem_erase _ _
      have h₂ : v ∉ B := fun h => (mem_compl.mp (mem_erase.mp h).2) hv
      have hb : insert u B = Aᶜ := insert_erase (mem_compl.mpr hu)
      have ht := hc u v huv B h₁ h₂
      rw [contrast_eq L u v B h₁ h₂, ← flip_insert u v B h₁ h₂, hb, ← flip_comp,
        compl_compl, abs_sub_le_iff] at ht
      linarith only [ht.2]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [flip_fixed i j A (iff_of_true hi hj)]
      exact le_add_of_nonneg_right he
    · rw [show flip i j A = flip j i A by simp only [flip, Equiv.swap_comm i j]]
      exact hh j i (linked_symm L i j hl) hj hi
    · exact hh i j hl hi hj
    · rw [flip_fixed i j A (iff_of_false hi hj)]
      exact le_add_of_nonneg_right he
  · intro ht i j hl A hi hj
    rw [contrast_eq L i j A hi hj, ← flip_insert i j A hi hj, ← flip_comp, abs_sub_le_iff]
    have h := ht i j hl (insert i A)ᶜ
    have h' := ht i j hl (flip i j (insert i A)ᶜ)
    rw [flip_twice] at h'
    constructor <;> linarith

/-- Invariance of the menu probabilities under allowed transpositions. -/
def SymmetricLaw : Prop := ∀ i j, Linked L i j → ∀ A, mass L A = mass L (flip i j A)

theorem symmetric_iff : SymmetricLaw L ↔ Controlled L 0 := by
  constructor
  · intro hs i j hl A hi hj
    apply le_of_eq
    rw [abs_eq_zero, contrast]
    apply sum_eq_zero
    intro B hb
    have h := hs i j hl (insert i B)
    rw [flip_insert i j B (fun h => hi (mem_powerset.mp hb h))
      (fun h => hj (mem_powerset.mp hb h))] at h
    exact sub_eq_zero.mpr h
  · intro hc i j hl A
    have hh (u v : α) (huv : Linked L u v) (hu : u ∈ A) (hv : v ∉ A) :
        mass L A = mass L (flip u v A) := by
      have h₁ : u ∉ A.erase u := notMem_erase _ _
      have h₂ : v ∉ A.erase u := fun h => hv (mem_erase.mp h).2
      have h := atom_bound L 0 hc u v huv _ h₁ h₂
      rw [← flip_insert u v _ h₁ h₂, insert_erase hu, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [flip_fixed i j A (iff_of_true hi hj)]
    · exact hh i j hl hi hj
    · rw [show flip i j A = flip j i A by simp only [flip, Equiv.swap_comm i j]]
      exact hh j i (linked_symm L i j hl) hj hi
    · rw [flip_fixed i j A (iff_of_false hi hj)]

theorem classification : Universal L ↔ SymmetricLaw L := by
  rw [universal_iff_two, two_round_iff L _ le_rfl, symmetric_iff, controlled_iff L _ le_rfl]

/-- With every other label present in R, variation is precisely the total
variation distance to the swapped menu law, even with repeated outcomes. -/
theorem variation_eq (i j : α) (hij : i ≠ j) (R : Finset α) (hi : i ∉ R) (hj : j ∉ R)
    (hu : insert i (insert j R) = univ) :
    variation L i j R = (∑ A, |mass L A - mass L (flip i j A)|) / 2 := by
  let f := fun A => |mass L A - mass L (flip i j A)|
  let g := fun B => |mass L (insert i B) - mass L (insert j B)|
  have hp : i ∉ insert j R := by simp [hi, hij]
  have h (B : Finset α) (hb : B ∈ R.powerset) :
      f B + f (insert j B) + (f (insert i B) + f (insert i (insert j B))) = 2 * g B := by
    have h₁ : i ∉ B := fun h => hi (mem_powerset.mp hb h)
    have h₂ : j ∉ B := fun h => hj (mem_powerset.mp hb h)
    have h₃ := flip_insert i j B h₁ h₂
    have h₄ : flip i j (insert j B) = insert i B := by
      rw [← h₃, flip_twice]
    unfold f g
    rw [flip_fixed i j B (iff_of_false h₁ h₂), h₃, h₄,
      flip_fixed i j (insert i (insert j B)) (by simp), abs_sub_comm (mass L (insert j B))]
    simp only [sub_self, abs_zero]
    ring
  change (∑ B ∈ R.powerset, g B) = (∑ A, f A) / 2
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm, mul_sum, ← powerset_univ, ← hu,
    sum_powerset_insert hp, sum_powerset_insert hj, sum_powerset_insert hj,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun B hb => (h B hb).symm

/-- A strictly positive law on all nonempty menus. A distinguished type
carries an alternating perturbation of a constant background. -/
def raw (i : α) (A : Finset α) : ℝ :=
  if A.Nonempty then
    (2 : ℝ) ^ Fintype.card α + 1 + if i ∈ A then (-2 : ℝ) ^ (A.card - 1) else 0
  else 0

def normalizer (i : α) := ∑ A, raw i A

theorem raw_pos (i : α) (A : Finset α) (ha : A.Nonempty) : 0 < raw i A := by
  rw [raw, ite_eq_left ha]
  split
  · have h : |(-2 : ℝ) ^ (A.card - 1)| ≤ 2 ^ Fintype.card α := by
      rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (card_le_univ A))
    linarith only [(abs_le.mp h).1]
  · positivity

theorem raw_nonneg (i : α) (A : Finset α) : 0 ≤ raw i A := by
  by_cases h : A.Nonempty
  · exact (raw_pos i A h).le
  · simp [raw, h]

theorem normalizer_pos (i : α) : 0 < normalizer i :=
  sum_pos' (fun A _ => raw_nonneg i A)
    ⟨{i}, mem_univ _, raw_pos i {i} (singleton_nonempty _)⟩

def alternating (i : α) : Law α (Finset α) where
  menu A := if A.Nonempty then A else {i}
  available A := by split <;> simp_all
  prob A := raw i A / normalizer i
  nonneg A := div_nonneg (raw_nonneg i A) (normalizer_pos i).le
  total := by
    rw [← sum_div]
    exact div_self (normalizer_pos i).ne'

theorem alternating_mass (i : α) (A : Finset α) :
    mass (alternating i) A = raw i A / normalizer i := by
  unfold mass mean
  rw [sum_eq_single A]
  · by_cases h : A.Nonempty <;> simp [alternating, raw, h]
  · intro B _ hb
    by_cases h : B.Nonempty <;> simp [alternating, raw, h, hb]
  · simp

theorem alternating_linked (i u v : α) : Linked (alternating i) u v := by
  have hn : (univ : Finset α).Nonempty := ⟨i, mem_univ _⟩
  exact ⟨univ, div_pos (raw_pos i univ hn) (normalizer_pos i), by simp [alternating, hn]⟩

def direction (i u v : α) : ℝ :=
  (if i = u then 1 else 0) - (if i = v then 1 else 0)

theorem alternating_atom (i u v : α) (A : Finset α) (hu : u ∉ A) (hv : v ∉ A) :
    mass (alternating i) (insert u A) - mass (alternating i) (insert v A) =
      direction i u v * (-2 : ℝ) ^ A.card / normalizer i := by
  rw [alternating_mass, alternating_mass, ← sub_div]
  simp only [raw, insert_nonempty, ite_true, mem_insert, card_insert_of_notMem hu,
    card_insert_of_notMem hv, Nat.add_sub_cancel, direction]
  by_cases h : i = u <;> by_cases h' : i = v <;> by_cases h'' : i ∈ A <;>
    simp_all

theorem alternating_test (i : α) : TwoRound (alternating i) (1 / normalizer i) := by
  have he := (one_div_pos.mpr (normalizer_pos i)).le
  rw [two_round_iff _ _ he, ← controlled_iff _ _ he]
  intro u v _ A hu hv
  have h : contrast (alternating i) u v A =
      direction i u v * ((-2 : ℝ) + 1) ^ A.card / normalizer i := by
    rw [contrast, ← weight_sum, mul_sum, sum_div]
    apply sum_congr rfl
    intro B hb
    exact alternating_atom _ _ _ _ (fun h => hu (mem_powerset.mp hb h))
      (fun h => hv (mem_powerset.mp hb h))
  rw [h, abs_div, abs_of_pos (normalizer_pos i), abs_mul, abs_pow]
  apply div_le_div_of_nonneg_right _ (normalizer_pos i).le
  unfold direction
  split <;> split <;> norm_num

/-- A single law simultaneously attains all atom bounds in the distinguished
direction and the variation bound on every subcube. -/
theorem alternating_variation (i j : α) (hij : i ≠ j)
    (R : Finset α) (hi : i ∉ R) (hj : j ∉ R) :
    variation (alternating i) i j R = 3 ^ R.card * (1 / normalizer i) := by
  calc
    _ = ∑ S ∈ R.powerset, (2 : ℝ) ^ S.card / normalizer i := by
      apply sum_congr rfl
      intro S hs
      rw [alternating_atom _ _ _ S (fun h => hi (mem_powerset.mp hs h))
        (fun h => hj (mem_powerset.mp hs h)), abs_div, abs_of_pos (normalizer_pos i),
        abs_mul, abs_pow]
      norm_num [direction, hij]
    _ = _ := by rw [← sum_div, weight_sum, mul_one_div]; norm_num

omit [Fintype α] in
/-- Structural version of the transposition criterion. -/
theorem mass_pos (A : Finset α) :
    0 < mass L A ↔ ∃ w, 0 < L.prob w ∧ L.menu w = A := by
  unfold mass mean
  constructor
  · intro h
    by_contra hn
    have hz (w : Ω) : L.prob w * (if L.menu w = A then (1 : ℝ) else 0) = 0 := by
      split
      next he =>
        have hh : L.prob w ≤ 0 := le_of_not_gt fun hp => hn ⟨w, hp, he⟩
        simp [(L.nonneg w).antisymm hh]
      · simp
    simp only [hz, sum_const_zero, lt_self_iff_false] at h
  · rintro ⟨w, hp, he⟩
    refine sum_pos' (fun v _ => mul_nonneg (L.nonneg v) (by dsimp only; split <;> norm_num)) ?_
    exact ⟨w, mem_univ _, by simp [he, hp]⟩

omit [Fintype α] in
theorem menu_nonnegative (A : Finset α) : 0 ≤ mass L A := by
  unfold mass mean
  exact sum_nonneg fun w _ => mul_nonneg (L.nonneg w) (by dsimp only; split <;> norm_num)

omit [Fintype α] in
theorem mass_link {A : Finset α} (ha : 0 < mass L A) {i j : α} (hi : i ∈ A) (hj : j ∈ A) :
    Linked L i j := by
  obtain ⟨w, hw, rfl⟩ := (mass_pos L A).mp ha
  exact ⟨w, hw, hi, hj⟩

theorem linked_trans (hs : SymmetricLaw L) {i j k : α}
    (hij : Linked L i j) (hjk : Linked L j k) : Linked L i k := by
  by_cases h : i = k
  · subst k
    obtain ⟨w, hw, hi, _⟩ := hij
    exact ⟨w, hw, hi, hi⟩
  by_cases h' : j = k
  · subst k; exact hij
  obtain ⟨w, hw, hj, hk⟩ := hjk
  have hp := (mass_pos L (L.menu w)).mpr ⟨w, hw, rfl⟩
  rw [hs i j hij] at hp
  exact mass_link L hp (by rw [mem_flip, Equiv.swap_apply_left]; exact hj)
    (by rw [mem_flip, Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm h')]; exact hk)

theorem flip_card (i j : α) (A : Finset α) : (flip i j A).card = A.card := by
  have h : flip i j A = A.image (Equiv.swap i j) := by
    ext a
    rw [mem_flip, mem_image]
    constructor
    · exact fun ha => ⟨_, ha, Equiv.swap_apply_self _ _ _⟩
    · rintro ⟨b, hb, rfl⟩; rwa [Equiv.swap_apply_self]
  rw [h, card_image_of_injective _ (Equiv.swap i j).injective]

theorem class_mass (hs : SymmetricLaw L) (n : ℕ) (A B : Finset α)
    (hc : A.card = B.card) (hn : (A \ B).card ≤ n)
    (h : ∀ i ∈ A, ∀ j ∈ B, Linked L i j) : mass L A = mass L B := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases he : A = B
    · rw [he]
    have hu : ∃ i ∈ A, i ∉ B := by
      by_contra! hn
      exact he (eq_of_subset_of_card_le (fun _ h => hn _ h) hc.ge)
    have hv : ∃ i ∈ B, i ∉ A := by
      by_contra! hn
      exact he (eq_of_subset_of_card_le (fun _ h => hn _ h) hc.le).symm
    obtain ⟨i, hi, hni⟩ := hu
    obtain ⟨j, hj, hnj⟩ := hv
    have hsub : flip i j A \ B ⊆ A \ B := by
      intro a ha
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
      rw [mem_flip] at h₁
      have h₃ : a ≠ i := by
        rintro rfl; rw [Equiv.swap_apply_left] at h₁; exact hnj h₁
      have h₄ : a ≠ j := fun h => h₂ (h.symm ▸ hj)
      rw [Equiv.swap_apply_of_ne_of_ne h₃ h₄] at h₁
      exact mem_sdiff.mpr ⟨h₁, h₂⟩
    have hlt : (flip i j A \ B).card < n := by
      apply lt_of_lt_of_le _ hn
      apply card_lt_card
      refine (ssubset_iff_of_subset hsub).mpr ⟨i, mem_sdiff.mpr ⟨hi, hni⟩, ?_⟩
      simp [mem_flip, hnj]
    rw [hs i j (h i hi j hj)]
    apply ih _ hlt _ ((flip_card _ _ _).trans hc) le_rfl
    intro a ha b hb
    rw [mem_flip] at ha
    by_cases h₁ : a = i
    · subst a; exact h i hi b hb
    by_cases h₂ : a = j
    · subst a
      exact linked_trans L hs (linked_symm L _ _ (h i hi j hj)) (h i hi b hb)
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at ha
    exact h _ ha _ hb

/-- For every positive menu, any equally large menu formed from its
co-offer neighborhood must have exactly the same probability. -/
def BlockUniform : Prop := ∀ A B : Finset α, 0 < mass L A → A.card = B.card →
  (∀ j ∈ B, ∃ i ∈ A, Linked L i j) → mass L A = mass L B

theorem block_classification : Universal L ↔ BlockUniform L := by
  rw [classification]
  constructor
  · intro hs A B ha hc hb
    apply class_mass L hs _ A B hc le_rfl
    intro i hi j hj
    obtain ⟨u, hu, huv⟩ := hb j hj
    exact linked_trans L hs (mass_link L ha hi hu) huv
  · intro h i j hl A
    have eq (B : Finset α) (hb : 0 < mass L B) : mass L B = mass L (flip i j B) := by
      apply h B _ hb (flip_card i j B).symm
      intro b hm
      rw [mem_flip] at hm
      refine ⟨_, hm, ?_⟩
      by_cases hi : b = i
      · subst b; rw [Equiv.swap_apply_left]; exact linked_symm L _ _ hl
      by_cases hj : b = j
      · subst b; rwa [Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj] at hm ⊢
      exact mass_link L hb hm hm
    rcases (menu_nonnegative L A).eq_or_lt with ha | ha
    · rcases (menu_nonnegative L (flip i j A)).eq_or_lt with hb | hb
      · exact ha.symm.trans hb
      · simpa only [flip_twice] using (eq _ hb).symm
    · exact eq _ ha

end
end Coupons
