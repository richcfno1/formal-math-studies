import Tables

/-!
# Invertible local changes on trilinear forms

Each list contains the nonzero row masks on one side. The maps on
covectors use only the displayed input and output coordinates. The
identities hold over any commutative ring, in particular over ℤ.
-/

namespace RectTest

variable {R : Type} [CommRing R]

def rawForm (A B : List ℕ) (f g h : ℕ → R) : R :=
  ((0 :: A).map fun x =>
    ((0 :: B).map fun y => f x * g y * h (x &&& y)).sum).sum

def edgeForm (A B : List ℕ) (f g h : ℕ → R) : R :=
  f 0 * g 0 * h 0 +
    (A.map fun x =>
      (B.map fun y => if x &&& y = 0 then 0 else f x * g y * h (x &&& y)).sum).sum

def inputShift (A : List ℕ) (t : R) (f : ℕ → R) (x : ℕ) : R :=
  if x = 0 then f 0 + t * (A.map f).sum else f x

def outputShift (t : R) (h : ℕ → R) (z : ℕ) : R :=
  if z = 0 then h 0 else h z + t * h 0

theorem input_cancel (A : List ℕ) (ha : 0 ∉ A) (t : R) (f : ℕ → R) :
    inputShift A (-t) (inputShift A t f) = f := by
  have hmap : A.map (inputShift A t f) = A.map f := by
    apply List.map_congr_left
    intro x hx
    have h : x ≠ 0 := fun e => ha (e ▸ hx)
    simp only [inputShift, ite_eq_right h]
  funext x
  by_cases hx : x = 0
  · subst x
    simp [inputShift, hmap]
  · simp [inputShift, hx]

theorem output_cancel (t : R) (h : ℕ → R) :
    outputShift (-t) (outputShift t h) = h := by
  funext z
  by_cases hz : z = 0 <;> simp [outputShift, hz]

/-- Subtract the constant empty-output slice from the whole table.
The only terms left in the difference have two nonzero inputs. -/
theorem split_empty (A B : List ℕ) (f g h : ℕ → R) :
    rawForm A B f g h = (f 0 + (A.map f).sum) * (g 0 + (B.map g).sum) * h 0 +
      (A.map fun x => (B.map fun y =>
        if x &&& y = 0 then 0 else f x * g y * (h (x &&& y) - h 0)).sum).sum := by
  have row (x : ℕ) :
      ((0 :: B).map fun y => f x * g y * h (x &&& y)).sum =
      f x * (g 0 + (B.map g).sum) * h 0 +
      (B.map fun y => if x &&& y = 0 then 0 else f x * g y * (h (x &&& y) - h 0)).sum := by
    have cell (y : ℕ) : f x * g y * h (x &&& y) = f x * g y * h 0 +
        (if x &&& y = 0 then 0 else f x * g y * (h (x &&& y) - h 0)) := by
      split
      · rename_i he
        rw [he, add_zero]
      · ring
    simp only [List.map_cons, List.sum_cons, Nat.and_zero]
    rw [show (fun y => f x * g y * h (x &&& y)) = _ from funext cell,
      List.sum_map_add, List.sum_map_mul_right B (fun y => f x * g y) (h 0),
      List.sum_map_mul_left B g (f x)]
    ring
  simp only [rawForm, row]
  simp only [List.sum_map_add, Nat.zero_and, ite_true, List.map_cons,
    List.sum_cons]
  rw [List.sum_map_mul_right A (fun x => f x * (g 0 + (B.map g).sum)) (h 0),
    List.sum_map_mul_right A f]
  simp
  ring

theorem raw_to_edge (A B : List ℕ) (ha : 0 ∉ A) (hb : 0 ∉ B) (f g h : ℕ → R) :
    rawForm A B f g h =
      edgeForm A B (inputShift A 1 f) (inputShift B 1 g) (outputShift (-1) h) := by
  rw [split_empty, edgeForm]
  congr 1
  · simp [inputShift, outputShift]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have h₁ : x ≠ 0 := fun e => ha (e ▸ hx)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have h₂ : y ≠ 0 := fun e => hb (e ▸ hy)
  by_cases hz : x &&& y = 0 <;> simp [hz, inputShift, outputShift, h₁, h₂, sub_eq_add_neg]

theorem edge_to_raw (A B : List ℕ) (ha : 0 ∉ A) (hb : 0 ∉ B) (f g h : ℕ → R) :
    edgeForm A B f g h =
      rawForm A B (inputShift A (-1) f) (inputShift B (-1) g) (outputShift 1 h) := by
  have hf := input_cancel A ha (-1) f
  have hg := input_cancel B hb (-1) g
  rw [neg_neg] at hf hg
  rw [raw_to_edge A B ha hb, hf, hg, output_cancel]

/-- Specialize the two coordinate identities to a certified layout. -/
theorem realized_forms {L A B : List (ℕ × ℕ)} {n : ℕ} (hL : realizes L A B n)
    (f g h : ℕ → R) :
    let xs := A.map Prod.snd
    let ys := B.map Prod.snd
    rawForm xs ys f g h =
        edgeForm xs ys (inputShift xs 1 f) (inputShift ys 1 g) (outputShift (-1) h) ∧
    edgeForm xs ys f g h =
        rawForm xs ys (inputShift xs (-1) f) (inputShift ys (-1) g) (outputShift 1 h) := by
  have ha := (List.nodup_cons.mp hL.2.2.1.2.1).1
  have hb := (List.nodup_cons.mp hL.2.2.2.1.2.1).1
  exact ⟨raw_to_edge _ _ ha hb f g h, edge_to_raw _ _ ha hb f g h⟩

end RectTest
