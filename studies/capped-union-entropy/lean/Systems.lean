import Entropy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace Capped
open Finset

abbrev Family (I : Type) := Finset (Finset I)

def Closed {I : Type} [DecidableEq I] (F : Family I) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def deg {I : Type} [DecidableEq I] (F : Family I) (i : I) : ℕ :=
  (F.filter fun x => i ∈ x).card

structure System {I J : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
    (B : Finset J → Family I) (m : ℕ) : Prop where
  pos : 0 < m
  single : ∀ j, (B {j}).card = m
  closed : ∀ T V, ∀ x ∈ B T, ∀ y ∈ B V, x ∪ y ∈ B (T ∪ V)
  low : ∀ i, 2 * ∑ j : J, deg (B {j}) i < Fintype.card J * m
  small : ∀ T, 2 ≤ T.card → (B T).card ≤ m

def Preserves {I J : Type} [DecidableEq I] [DecidableEq J]
    (B : Finset J → Family I) (m : ℕ) : Prop :=
  ∀ j k : J, j ≠ k → ∀ z : Finset I,
    (((B {j}) ×ˢ (B {k})).filter fun p => p.1 ∪ p.2 = z).card ≤ m

structure Suppresses {I J : Type} [DecidableEq I] [DecidableEq J]
    (B : Finset J → Family I) (m : ℕ) : Prop where
  gap : ∀ T, 2 ≤ T.card → (B T).card < m
  separate : ∀ j k : J, j ≠ k → Disjoint (B {j}) (B {k})

variable {K I : Type} [Fintype K] [DecidableEq K] [DecidableEq I]

def flatten (f : K → Finset I) : Finset (K × I) :=
  univ.biUnion fun k => (f k).image (fun i => (k,i))

def box (A : K → Family I) : Family (K × I) :=
  (Fintype.piFinset A).image flatten

variable [Fintype I]

def part (x : Finset (K × I)) (k : K) := univ.filter fun i => (k,i) ∈ x

omit [Fintype K] in
@[simp] theorem mem_part {x : Finset (K × I)} {k : K} {i : I} :
    i ∈ part x k ↔ (k,i) ∈ x := by simp [part]

omit [Fintype K] in
@[simp] theorem part_union (x y : Finset (K × I)) (k : K) :
    part (x ∪ y) k = part x k ∪ part y k := by ext; simp

@[simp] theorem part_flatten (f : K → Finset I) (k : K) :
    part (flatten f) k = f k := by ext; simp [flatten]

@[simp] theorem flatten_part (x : Finset (K × I)) :
    flatten (part x) = x := by
  ext ⟨k,i⟩
  simp [flatten]

theorem mem_box (A : K → Family I) (x : Finset (K × I)) :
    x ∈ box A ↔ ∀ k, part x k ∈ A k := by
  constructor
  · intro hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    simpa only [part_flatten] using Fintype.mem_piFinset.mp hf
  · intro h
    exact mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr h, flatten_part x⟩

theorem flat_inj : Function.Injective (flatten : (K → Finset I) → Finset (K × I)) := by
  intro f g h
  ext k i
  have hh := congrArg (fun x => part x k) h
  simpa using congrArg (fun t : Finset I => i ∈ t) hh

theorem box_card (A : K → Family I) : (box A).card = ∏ k, (A k).card := by
  rw [box,card_image_of_injective _ flat_inj,Fintype.card_piFinset]

theorem box_deg (A : K → Family I) (k : K) (i : I) :
    deg (box A) (k,i) * (A k).card = deg (A k) i * (box A).card := by
  let B := fun j => if j = k then (A j).filter fun x => i ∈ x else A j
  have he : ((box A).filter fun x => (k,i) ∈ x) = box B := by
    ext x
    rw [mem_filter,mem_box,mem_box]
    constructor
    · rintro ⟨hx,hi⟩ j
      by_cases hj : j = k
      · subst j; simp [B,hx,hi]
      · simpa [B,hj] using hx j
    · intro h
      have hu := h k
      simp only [B,ite_true,mem_filter,mem_part] at hu
      refine ⟨fun j => ?_,hu.2⟩
      by_cases hj : j = k
      · subst j; exact hu.1
      · simpa [B,hj] using h j
  rw [deg,he,box_card,box_card,← prod_erase_mul _ _ (mem_univ k),
    ← prod_erase_mul _ (fun j => (A j).card) (mem_univ k)]
  have hh : (∏ j ∈ univ.erase k, (B j).card) = ∏ j ∈ univ.erase k, (A j).card :=
    prod_congr rfl fun j hj => by simp [B,(mem_erase.mp hj).1]
  rw [hh,show (B k).card = deg (A k) i by simp [B,deg]]
  ring

theorem box_fiber (A B : K → Family I) (z : Finset (K × I)) :
    (((box A) ×ˢ (box B)).filter fun p => p.1 ∪ p.2 = z).card ≤
      ∏ k, (((A k) ×ˢ (B k)).filter fun p => p.1 ∪ p.2 = part z k).card := by
  let C := fun k => ((A k) ×ˢ (B k)).filter fun p => p.1 ∪ p.2 = part z k
  change _ ≤ ∏ k, (C k).card
  rw [← Fintype.card_piFinset]
  apply card_le_card_of_injOn (fun p k => (part p.1 k,part p.2 k))
  · intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro k
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_box _ _).mp hx k,(mem_box _ _).mp hy k⟩,
      by rw [← hz,part_union]⟩
  · intro p _ q _ he
    apply Prod.ext
    · have h : part p.1 = part q.1 := funext fun k => congrArg Prod.fst (congrFun he k)
      simpa only [flatten_part] using congrArg flatten h
    · have h : part p.2 = part q.2 := funext fun k => congrArg Prod.snd (congrFun he k)
      simpa only [flatten_part] using congrArg flatten h

end Capped
