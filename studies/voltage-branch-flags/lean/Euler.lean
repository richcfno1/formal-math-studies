import Surface
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def follow (u : V) : List V → V
  | [] => u
  | x :: xs => follow (u + x) xs

theorem follow_sum (u : V) (xs : List V) : follow u xs = u + xs.sum := by
  induction xs generalizing u with
  | nil => simp [follow]
  | cons x xs ih => simp [follow, ih, add_assoc]

/-- Each puncture is traversed oppositely in its own polygon. -/
def mainFace (xs ys : List V) := xs ++ xs.reverse.map Neg.neg ++ ys

theorem face_translation (u : V) (xs ys : List V) :
    follow u (mainFace xs ys) = u + ys.sum := by
  rw [follow_sum]
  have hn : (xs.map Neg.neg).sum = -xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, add_comm]
  simp [mainFace, hn]

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Fintype V]

def polygons (zs : List V) : ℕ :=
  Nat.card (V ⧸ sheets p [follow 0 zs])

def punctureCells (ys : List V) : ℕ :=
  (ys.map fun y => polygons p [-y]).sum

def euler (xs ys : List V) : ℤ :=
  Fintype.card V - ((xs.length : ℤ) + ys.length) * Fintype.card V +
    polygons p (mainFace xs ys) + punctureCells p ys

theorem identity_faces (xs ys : List V) (h : ys.sum = 0) :
    polygons p (mainFace xs ys) = Fintype.card V := by
  rw [polygons, face_translation, h, add_zero, face_returns, ite_eq_left rfl, Nat.sub_zero,
      Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]

theorem ramified_cells (ys : List V) (h : ∀ y ∈ ys, y ≠ 0) :
    punctureCells p ys = ys.length * p ^ (finrank (ZMod p) V - 1) := by
  induction ys with
  | nil => simp [punctureCells]
  | cons y ys ih =>
    obtain ⟨hy, hs⟩ := List.forall_mem_cons.mp h
    change polygons p [-y] + punctureCells p ys = _
    rw [ih hs, polygons, face_returns, follow_sum, List.length_cons, Nat.succ_mul]
    simp [hy, add_comm]

theorem branched_euler (g : ℕ) (xs ys : List V) (h : presentation g xs ys) :
    euler p xs ys =
      (2 - 2 * (g : ℤ)) * Fintype.card V -
        (ys.length : ℤ) * (Fintype.card V - (p : ℤ) ^ (finrank (ZMod p) V - 1)) := by
  rw [euler, h.1, identity_faces _ _ _ h.2.2.1, ramified_cells _ _ h.2.2.2]
  push_cast
  ring

end Ramification
