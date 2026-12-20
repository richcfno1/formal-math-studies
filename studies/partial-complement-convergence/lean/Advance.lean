import Border

noncomputable section
namespace Dispersion
open Finset


def eventual (d : Track) (x y : ℕ) := ∃ m : ℕ, ∀ k ≥ m, d k x = y

def settled (d : Track) (x : ℕ) := by
  classical
  exact if h : ∃ y, eventual d x y then h.choose else 0

structure Front (d e : Track) (i j : ℕ) : Prop where
  rect : Rect (settled d) (settled e) i j
  A : ∀ m, i+j ≤ m → ∀ x < i, d m x = settled d x
  B : ∀ m, i+j ≤ m → ∀ y < j, e m y = settled e y
  C : ∀ m, i+j ≤ m → j ≤ d m i
  D : ∀ m, i+j ≤ m → i ≤ e m j

variable {d e : Track} {x y i j m : ℕ}

theorem fixed (h : ∀ k ≥ m, d k x = y) : settled d x = y := by
  classical
  have a : ∃ y, eventual d x y := ⟨y,m,h⟩
  unfold settled
  rw [dite_eq_left a]
  obtain ⟨n,b⟩ := a.choose_spec
  exact (b (max n m) (le_max_left _ _)).symm.trans (h _ (le_max_right n m))

theorem Front.swap (h : Front d e i j) : Front e d j i := by
  refine ⟨h.rect.flip,?_,?_,?_,?_⟩
  · rw [add_comm]; exact h.B
  · rw [add_comm]; exact h.A
  · rw [add_comm]; exact h.D
  rw [add_comm]; exact h.C

theorem Front.start (d e : Track) : Front d e 0 0 := by
  refine ⟨origin _ _,?_,?_,?_,?_⟩ <;> simp

theorem Front.left (h : Front d e i j) (hm : i+j ≤ m) :
    area (d m) i = area (settled d) i :=
  sum_congr rfl (fun x hx => h.A _ hm x (mem_range.mp hx))

theorem Front.right (h : Front d e i j) (hm : i+j ≤ m) :
    area (e m) j = area (settled e) j :=
  sum_congr rfl (fun y hy => h.B _ hm y (mem_range.mp hy))

theorem Step.monotone {d e : Seq} (h : Step d e) : Monotone e := by
  apply monotone_nat_of_le_succ
  intro j
  by_contra! a
  have t := (h (e (j+1)) j).mp a
  have w := h (e (j+1)) (j+1)
  rw [area_succ e] at w
  omega

theorem Pair.monoA (u : Pair d e) (m : ℕ) (hm : 0 < m) : Monotone (d m) := by
  cases m with
  | zero => omega
  | succ m => exact (u.2 m).monotone

theorem Front.extend (h : Front d e i j)
    (v : ∀ m, 0 < m → Monotone (d m))
    (a : area (settled d) i ≤ area (settled e) j)
    (b : ∀ m, i+j < m → d m i = j) (c : ∀ m, i+j < m → i < e m j) :
    Front d e (i+1) j := by
  have z := fixed (d := d) (x := i) (y := j) (m := i+j+1) b
  refine ⟨h.rect.extend a z,?_,?_,?_,?_⟩
  · intro m hm x hx
    by_cases e : x = i
    · rw [e,z,b _ (by omega)]
    exact h.A m (by omega) x (by omega)
  · intro m hm
    exact h.B _ (by omega)
  · intro m hm
    exact (b m (by omega)).ge.trans (v m (by omega) (Nat.le_succ _))
  intro m hm
  exact c _ (by omega)

theorem Front.testA (h : Front d e i j) (u : Pair d e) (hm : i+j ≤ m) :
    i < e m j ↔ area (settled d) i + d m i ≤ j + area (settled e) j := by
  rw [u.1 m i j, area_succ,h.left hm,h.right hm]

theorem Front.testB (h : Front d e i j) (u : Pair d e) (hm : i+j ≤ m) :
    j < d (m+1) i ↔ area (settled e) j + e m j ≤ i + area (settled d) i := by
  rw [u.2 m j i, area_succ,h.right hm,h.left (Nat.le_succ_of_le hm)]

theorem Front.steady (h : Front d e i j) (u : Pair d e)
    (w : area (settled d) i = area (settled e) j) (hm : i+j ≤ m) :
    j < d m i ↔ j < d (i+j) i := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have a := h.testA u hm
    have b := h.testB u hm
    omega

theorem Front.advance (h : Front d e i j) (u : Pair d e) :
    Front d e (i+1) j ∨ Front d e i (j+1) := by
  rcases lt_trichotomy (area (settled d) i) (area (settled e) j) with a|a|a
  · left
    have t (m : ℕ) (hm : i+j < m) : d m i = j := by
      cases m with
      | zero => omega
      | succ m =>
        have w : i+j ≤ m := by omega
        have v := h.testB u w
        have := h.D _ w
        have := h.C (m+1) (by omega)
        omega
    refine h.extend u.monoA a.le t ?_
    intro m hm
    have := h.testA u hm.le
    have := t _ hm
    omega
  · by_cases t : j < d (i+j) i
    · right
      apply Front.swap
      refine h.swap.extend (fun m _ => (u.1 m).monotone) a.symm.le ?_ ?_
      · intro m hm
        have w : i+j ≤ m := by omega
        have := h.steady u a w
        have := h.testA u w
        have := h.D _ w
        omega
      intro m hm
      exact (h.steady u a (by omega)).mpr t
    left
    refine h.extend u.monoA a.le ?_ ?_
    · intro m hm
      have := h.steady u a hm.le
      have := h.C _ hm.le
      omega
    intro m hm
    have := h.steady u a hm.le
    have := h.testA u hm.le
    omega
  right
  apply Front.swap
  have t (m : ℕ) (hm : i+j ≤ m) : e m j = i := by
    have := h.testA u hm
    have := h.D _ hm
    have := h.C _ hm
    omega
  refine h.swap.extend (fun m _ => (u.1 m).monotone) a.le (fun m hm => t _ (by omega)) ?_
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    have w : i+j ≤ m := by omega
    have := h.testB u w
    have := t _ w
    omega

end Dispersion
