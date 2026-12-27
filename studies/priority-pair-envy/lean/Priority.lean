import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! One object per agent, with an outside option. -/
noncomputable section
namespace Priority
open Finset

structure Ranking (G : Type) where
  score : G → ℕ
  strict : ∀ x y, 0 < score x → score x = score y → x = y

variable {G : Type} [DecidableEq G]

def takeBest (a : Ranking G) (S : Finset G) :=
  S.filter fun x => 0 < a.score x ∧ ∀ y ∈ S, a.score y ≤ a.score x

def rest (a : Ranking G) (S : Finset G) := S \ takeBest a S

omit [DecidableEq G] in
theorem pick_one (a : Ranking G) (S : Finset G) : (takeBest a S).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hp,h⟩ := mem_filter.mp hx
  obtain ⟨hy,_,hh⟩ := mem_filter.mp hy
  exact a.strict _ _ hp (le_antisymm (hh _ hx) (h _ hy))

omit [DecidableEq G] in
theorem pick_mem (a : Ranking G) (S : Finset G) : takeBest a S ⊆ S := filter_subset _ _

omit [DecidableEq G] in
theorem pick_exists (a : Ranking G) {S : Finset G} {x : G} (hx : x ∈ S)
    (hp : 0 < a.score x) : (takeBest a S).Nonempty := by
  obtain ⟨y,hy,hh⟩ := exists_max_image S a.score ⟨x,hx⟩
  exact ⟨y,mem_filter.mpr ⟨hy,hp.trans_le (hh _ hx),hh⟩⟩

omit [DecidableEq G] in
theorem pick_mono (a : Ranking G) {S T : Finset G} (h : S ⊆ T) :
    (takeBest a S).card ≤ (takeBest a T).card := by
  rcases (takeBest a S).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨hm,hp,_⟩ := mem_filter.mp hx
  exact (pick_one _ _).trans (card_pos.mpr (pick_exists a (h hm) hp))

theorem rest_mono (a : Ranking G) {S T : Finset G} (h : S ⊆ T) :
    rest a S ⊆ rest a T := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨h hx,fun h' => he ?_⟩
  obtain ⟨_,hp,hh⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨hx,hp,fun y hy => hh _ (h hy)⟩

def Near (S T : Finset G) := S ⊆ T ∧ T.card ≤ S.card + 1

theorem rest_near (a : Ranking G) (S : Finset G) : Near (rest a S) S := by
  have h := card_sdiff_add_card_eq_card (pick_mem a S)
  have h' := pick_one a S
  exact ⟨sdiff_subset,by unfold rest; omega⟩

theorem near_step (a : Ranking G) {S T : Finset G} (h : Near S T) :
    Near (rest a S) (rest a T) := by
  refine ⟨rest_mono a h.1,?_⟩
  have h₁ := pick_mono a h.1
  have h₂ := card_sdiff_add_card_eq_card (pick_mem a S)
  have h₃ := card_sdiff_add_card_eq_card (pick_mem a T)
  have h₄ := h.2
  unfold rest
  omega

/-- The outsiders are indexed by their position in a fixed relative order. -/
structure Scene (G : Type) where
  initial : Finset G
  A : Ranking G
  B : Ranking G
  other : ℕ → Ranking G

variable (D : Scene G)

def walk (i : ℕ) : ℕ → Finset G → Finset G
  | 0, S => S
  | k+1, S => rest (D.other (i+k)) (walk i k S)

def stock (i : ℕ) := walk D 0 i D.initial

def later (a : Ranking G) (i j : ℕ) := walk D i (j-i) (rest a (stock D i))

theorem stock_step (i : ℕ) : stock D (i+1) = rest (D.other i) (stock D i) := by
  simp only [stock,walk,zero_add]

theorem stock_nested {i j : ℕ} (h : i ≤ j) : stock D j ⊆ stock D i := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    rw [stock_step]
    exact Subset.trans (rest_near _ _).1 ih

theorem stock_walk (i k : ℕ) : walk D i k (stock D i) = stock D (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,ih,← stock_step,Nat.add_assoc]

theorem walk_near (i k : ℕ) {S T : Finset G} (h : Near S T) :
    Near (walk D i k S) (walk D i k T) := by
  induction k with
  | zero => exact h
  | succ k ih => exact near_step _ ih

theorem after_near (a : Ranking G) {i j : ℕ} (h : i ≤ j) :
    Near (later D a i j) (stock D j) := by
  have hh := walk_near D i (j-i) (rest_near a (stock D i))
  rwa [stock_walk,Nat.add_sub_of_le h] at hh

theorem after_subset (a : Ranking G) (i j : ℕ) : later D a i j ⊆ rest a (stock D i) := by
  unfold later
  generalize j-i=k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact Subset.trans (rest_near _ _).1 ih

def Honest (a : Ranking G) (u : G → ℝ) :=
  (∀ x, 0 < u x → 0 < a.score x) ∧ (∀ x y, u x < u y → a.score x < a.score y)

def pay (u : G → ℝ) (a : Ranking G) (S : Finset G) := ∑ x ∈ takeBest a S, u x

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_no {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag,h]

def demand (u : G → ℝ) (S : Finset G) := S.filter fun x => 0 < u x

def binary (u : G → ℝ) := fun x => flag (0 < u x)

omit [DecidableEq G] in
theorem binary_pay (u : G → ℝ) (a : Ranking G) (S : Finset G) :
    pay (binary u) a S = ((demand u (takeBest a S)).card : ℝ) := by
  classical
  simp [pay,binary,demand,flag,sum_boole]

omit [DecidableEq G] in
theorem hits (u : G → ℝ) (hu : Honest D.A u) (S : Finset G) :
    pay (binary u) D.A S = flag (0 < (demand u S).card) := by
  rw [binary_pay]
  by_cases h : 0 < (demand u S).card
  · obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨y,hy⟩ := pick_exists D.A hx (hu.1 x hp)
    have hv : 0 < u y := by
      by_contra! he
      exact ((mem_filter.mp hy).2.2 x hx).not_gt (hu.2 y x (he.trans_lt hp))
    have hh := card_pos.mpr (show (demand u (takeBest D.A S)).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,hv⟩⟩)
    have hl := (card_le_card (filter_subset (fun x => 0 < u x) (takeBest D.A S))).trans
      (pick_one D.A S)
    rw [flag_yes h,show (demand u (takeBest D.A S)).card = 1 from le_antisymm hl hh]
    simp
  · have he : demand u (takeBest D.A S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      exact h (card_pos.mpr ⟨x,mem_filter.mpr ⟨pick_mem _ _ hx,hp⟩⟩)
    rw [flag_no h,he]; simp


omit [DecidableEq G] in
theorem sub_demand (u : G → ℝ) {S T : Finset G} (h : S ⊆ T) : demand u S ⊆ demand u T :=
  filter_subset_filter _ h

theorem near_demand (u : G → ℝ) {S T : Finset G} (h : Near S T) :
    Near (demand u S) (demand u T) := by
  have h₁ := sub_demand u h.1
  have h₂ : demand u T \ demand u S ⊆ T \ S := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hT,hp⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨hT,fun hs => hb (mem_filter.mpr ⟨hs,hp⟩)⟩
  have h₃ := card_le_card h₂
  have h₄ := card_sdiff_add_card_eq_card h.1
  have h₅ := card_sdiff_add_card_eq_card h₁
  exact ⟨h₁,by have := h.2;omega⟩

theorem rest_count (u : G → ℝ) (hu : Honest D.A u) (S : Finset G)
    (hp : 0 < (demand u S).card) :
    (demand u (rest D.A S)).card + 1 = (demand u S).card := by
  have he : demand u (rest D.A S) = demand u S \ demand u (takeBest D.A S) := by
    ext i
    simp only [demand,rest,mem_filter,mem_sdiff]
    tauto
  have h := hits D u hu S
  rw [binary_pay,flag_yes hp] at h
  have he' : (demand u (takeBest D.A S)).card = 1 := by exact_mod_cast h
  rw [he,← he',card_sdiff_add_card_eq_card (sub_demand u (pick_mem D.A S))]

theorem cutoff (N : ℕ) (P : ℕ → Prop) (h : ∀ i j, i ≤ j → P j → P i) :
    ∃ k ≤ N, ∀ i < N, P i ↔ i < k := by
  induction N with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ N ih =>
    by_cases hp : P N
    · exact ⟨N+1,le_rfl,fun i hi => iff_of_true (h i N (by omega) hp) hi⟩
    · obtain ⟨k,hk,hh⟩ := ih
      refine ⟨k,by omega,fun i hi => ?_⟩
      by_cases he : i = N
      · subst i
        exact iff_of_false hp (by omega)
      · exact hh i (by omega)

theorem cuts (u : G → ℝ) (N : ℕ) :
    ∃ k p : ℕ, k ≤ N ∧ p ≤ N+1 ∧ (k < p ∨ p = 0) ∧
      ∀ i < N, (0 < (demand u (stock D i)).card ↔ i < p) ∧
        (1 < (demand u (stock D i)).card ↔ i < k) := by
  have monotone (i j : ℕ) (h : i ≤ j) : (demand u (stock D j)).card ≤
      (demand u (stock D i)).card := card_le_card (sub_demand u (stock_nested D h))
  obtain ⟨k,hk,hl⟩ := cutoff N (fun i => 1 < (demand u (stock D i)).card)
    (fun i j h h' => h'.trans_le (monotone i j h))
  obtain ⟨p,hp,hr⟩ := cutoff (N+1) (fun i => 0 < (demand u (stock D i)).card)
    (fun i j h h' => h'.trans_le (monotone i j h))
  refine ⟨k,p,hk,hp,?_,fun i hi => ⟨hr i (by omega),hl i hi⟩⟩
  by_cases hp' : p = 0
  · exact .inr hp'
  left
  by_contra! hn
  have h₁ := (hl (p-1) (by omega)).mpr (by omega)
  have h₂ := (near_demand u (rest_near (D.other (p-1)) (stock D (p-1)))).2
  rw [← stock_step,Nat.sub_add_cancel (by omega : 1 ≤ p)] at h₂
  have h₃ := (hr p (by omega)).mp (by omega)
  omega

end Priority
