import Boxes
import Shuffles

/-! # Transferring a frequency bound via permutations of a list of labels -/

namespace StrictMajority
open Finset
open scoped Classical

variable {I L J : Type} [Fintype I] [Fintype L] [SemilatticeSup L]
  [Fintype J] [DecidableEq J]

def word (t : J → L) (j : J) (e : Equiv.Perm J) := t (e j)

def allowed (t : J → L) (b : Equiv.Perm J → L) : Prop :=
  (∃ j, b = word t j) ∨ ∃ j k, j ≠ k ∧ word t j ≤ b ∧ word t k ≤ b

omit [Fintype L] [Fintype J] [DecidableEq J] in
theorem allowed_sup {t : J → L} {b c : Equiv.Perm J → L}
    (hb : allowed t b) (hc : allowed t c) : allowed t (b ⊔ c) := by
  rcases hb with ⟨j,rfl⟩ | ⟨j,k,hne,hj,hk⟩
  · rcases hc with ⟨k,rfl⟩ | ⟨u,v,hne,hu,hv⟩
    · by_cases h : j = k
      · subst k
        exact Or.inl ⟨j,sup_idem _⟩
      · exact Or.inr ⟨j,k,h,le_sup_left,le_sup_right⟩
    · exact Or.inr ⟨u,v,hne,hu.trans le_sup_right,hv.trans le_sup_right⟩
  · exact Or.inr ⟨j,k,hne,hj.trans le_sup_left,hk.trans le_sup_left⟩

variable (A : L → Family I) (t : J → L)
  (hc : ∀ a b, ∀ x ∈ A a, ∀ y ∈ A b, join x y ∈ A (a ⊔ b))

noncomputable def cover : Finset (Family (Equiv.Perm J × I)) :=
  (univ.filter (allowed t)).image (box A)

omit [Fintype L] in
theorem box_join
    (hc : ∀ a b, ∀ x ∈ A a, ∀ y ∈ A b, join x y ∈ A (a ⊔ b))
    (b c : Equiv.Perm J → L)
    (x) (hx : x ∈ box A b) (y) (hy : y ∈ box A c) :
    join x y ∈ box A (b ⊔ c) := by
  apply (box_mem _ _ _).mpr
  intro e
  exact hc _ _ _ ((box_mem _ _ _).mp hx e) _ ((box_mem _ _ _).mp hy e)

include hc in
theorem cover_compatible : Compatible (cover A t) := by
  intro S hS T hT
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hT
  exact ⟨box A (b ⊔ c), mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_univ _, allowed_sup (mem_filter.mp hb).2 (mem_filter.mp hc').2⟩),
    box_join A hc b c⟩

theorem word_mem (j : J) : box A (word t j) ∈ cover A t :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨j,rfl⟩⟩)

theorem cover_used (hA : ∀ l, 0 < (A l).card)
    (hu : ∃ j, ∃ x ∈ A (t j), ∃ i, x i = true) :
    ∃ C ∈ cover A t, ∃ y ∈ C, ∃ p, y p = true := by
  obtain ⟨j,x,hx,i,hi⟩ := hu
  choose f hf using fun l => card_pos.mp (hA l)
  let g := fun e : Equiv.Perm J => if e = Equiv.refl J then x else f (word t j e)
  refine ⟨_, word_mem A t j,Function.uncurry g, ?_,(Equiv.refl J,i), ?_⟩
  · apply (box_mem _ _ _).mpr
    intro e
    change g e ∈ _
    by_cases h : e = Equiv.refl J
    · subst e; simpa [g,word] using hx
    · simpa [g,h] using hf (word t j e)
  · simp [Function.uncurry,g,hi]

omit [Fintype L] [SemilatticeSup L] in
theorem word_size (hA : ∀ l, 0 < (A l).card) (j k : J) :
    (box A (word t j)).card = (box A (word t k)).card := by
  have h := shuffle_sum (fun a => sizeLog (A (t a))) j
  have h' := shuffle_sum (fun a => sizeLog (A (t a))) k
  have he : sizeLog (box A (word t j)) = sizeLog (box A (word t k)) := by
    rw [box_log A hA, box_log A hA]
    have : Nonempty J := ⟨j⟩
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (h.trans h'.symm)
  unfold sizeLog at he
  have p (a : J) : ((box A (word t a)).card : ℝ) ∈ Set.Ioi 0 :=
    Set.mem_Ioi.mpr (Nat.cast_pos.mpr (box_positive A hA _))
  exact_mod_cast Real.log_injOn_pos (p j) (p k) he

omit [Fintype L] in
theorem conflict (hA : ∀ l, 0 < (A l).card) (g : J → J → ℝ)
    (hg : ∀ j k l, t j ≤ l → t k ≤ l → sizeLog (A l) ≤ g j k)
    (hlt : (∑ j, ∑ k, g j k) < (Fintype.card J : ℝ) * ∑ j, sizeLog (A (t j)))
    {j k : J} (hne : j ≠ k) {b : Equiv.Perm J → L}
    (hj : word t j ≤ b) (hk : word t k ≤ b) :
    (box A b).card < (box A (word t j)).card := by
  suffices sizeLog (box A b) < sizeLog (box A (word t j)) by
    unfold sizeLog at this
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr (box_positive A hA _))
      (Nat.cast_pos.mpr (box_positive A hA _))).mp this
  rw [box_log A hA, box_log A hA]
  exact lt_of_le_of_lt (sum_le_sum fun e _ => hg _ _ (b e) (hj e) (hk e))
    (shuffle_lt _ g (fun a => hg a a (t a) le_rfl le_rfl) hlt hne)


include hc in
theorem Bound.shuffle [DecidableEq I] (h : Bound 1 2)
    (hA : ∀ l, 0 < (A l).card)
    (hu : ∃ j, ∃ x ∈ A (t j), ∃ i, x i = true)
    (g : J → J → ℝ)
    (hg : ∀ j k l, t j ≤ l → t k ≤ l → sizeLog (A l) ≤ g j k)
    (hlt : (∑ j, ∑ k, g j k) < (Fintype.card J : ℝ) * ∑ j, sizeLog (A (t j))) :
    ∃ i, (Fintype.card J : ℝ) ≤ 2 * ∑ j, mass (A (t j)) i := by
  let B := fun j => box A (word t j)
  let j₀ := hu.choose
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (box_positive A hA (word t j₀)).ne'
  have hn (j : J) : (B j).card = N+1 := (word_size A t hA j j₀).trans hN
  have hsmall {j k : J} (hne : j ≠ k) {b : Equiv.Perm J → L}
      (hj : word t j ≤ b) (hk : word t k ≤ b) : (box A b).card < N+1 :=
    lt_of_lt_of_eq (conflict A t hA g hg hlt hne hj hk) (hn j)
  have inj : Function.Injective B := by
    intro j k he
    by_contra hne
    have hsub : B j ⊆ box A (word t j ⊔ word t k) := by
      intro x hx
      have hy : x ∈ B k := he ▸ hx
      have hj := box_join A hc _ _ x hx x hy
      rwa [show join x x = x by funext i; simp [join]] at hj
    exact (hsmall hne le_sup_left le_sup_right).not_ge ((hn j) ▸ card_le_card hsub)
  have hmax (S) (hS : S ∈ cover A t) : S ∈ univ.image B ∨ S.card < N+1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
    rcases (mem_filter.mp hb).2 with ⟨j,rfl⟩ | ⟨j,k,hne,hj,hk⟩
    · exact Or.inl (mem_image_of_mem B (mem_univ j))
    · exact Or.inr (hsmall hne hj hk)
  have hs : ∀ S ∈ cover A t, S.card ≤ N+1 := by
    intro S hS
    rcases hmax _ hS with hm | hm
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact (hn j).le
    · exact hm.le
  have he : big (cover A t) N = univ.image B := by
    ext S
    rw [big,mem_filter]
    constructor
    · rintro ⟨hS,hc'⟩
      exact (hmax _ hS).resolve_right hc'.not_lt
    · intro hS
      obtain ⟨j,_,rfl⟩ := mem_image.mp hS
      exact ⟨word_mem A t j, hn j⟩
  obtain ⟨⟨e,i⟩,hi⟩ := h.mix _ B N (cover_compatible A t hc)
    (cover_used A t hA hu) hs he hn inj
  simp only [B, box_mass A hA,word] at hi
  rw [Equiv.sum_comp e (fun j => mass (A (t j)) i)] at hi
  exact ⟨i,hi⟩

end StrictMajority
