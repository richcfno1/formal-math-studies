import Advance

noncomputable section
namespace Dispersion
open Finset


variable {d e : Track} {x y i j m : ℕ}

theorem Pair.front (u : Pair d e) (m : ℕ) : ∃ i j, i+j = m ∧ Front d e i j := by
  induction m with
  | zero => exact ⟨0,0,rfl,Front.start _ _⟩
  | succ m ih =>
    obtain ⟨i,j,a,h⟩ := ih
    rcases h.advance u with w|w
    · exact ⟨i+1,j,by omega,w⟩
    exact ⟨i,j+1,by omega,w⟩

theorem Step.initial {d e : Seq} (h : Step d e) (j : ℕ) : area e j = 0 ↔ j ≤ d 0 := by
  induction j with
  | zero => simp [area]
  | succ j ih =>
    have a := h 0 j
    rw [area_succ] at a
    rw [area_succ]
    have b : area d 0 = 0 := by simp [area]
    omega

theorem Step.round {d e f : Seq} (a : Step d e) (b : Step e f) : f 0 = d 0 := by
  have t (j : ℕ) : j < f 0 ↔ j < d 0 := by
    have u := b j 0
    have w : area f 0 = 0 := by simp [area]
    have := a.initial (j+1)
    omega
  have := t (f 0)
  have := t (d 0)
  omega

theorem Pair.constA (u : Pair d e) (m : ℕ) : d m 0 = d 0 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ((u.1 m).round (u.2 m)).trans ih

theorem Pair.constB (u : Pair d e) (m : ℕ) : e m 0 = e 0 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ((u.2 m).round (u.1 (m+1))).trans ih

theorem Front.aspect (h : Front d e i j) (v : ∀ m, d m 0 = d 0 0) :
    j < (d 0 0 + 1)*(i+1) := by
  by_cases q : j ≤ d 0 0
  · exact (Nat.lt_succ_of_le q).trans_le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  have w : 0 < i := by
    by_contra! a
    rw [show i=0 by omega] at h
    have t := h.C j (by omega)
    rw [v] at t
    omega
  have z : settled d 0 = d 0 0 := (h.A _ (le_refl (i+j)) 0 w).symm.trans (v _)
  have p := h.rect.cells 0 w (d 0 0) (by omega)
  have b : 0 < settled e (d 0 0) := by omega
  exact (Nat.le_mul_of_pos_left _ b).trans_lt (h.rect.top (d 0 0) (by omega))

def time (d : Track) (x : ℕ) := (d 0 0 + 2)*(x+1)

theorem Front.reaches (h : Front d e i j) (v : ∀ m, d m 0 = d 0 0)
    (w : time d x ≤ i+j) : x < i := by
  have t := h.aspect v
  by_contra! a
  have z := Nat.mul_le_mul_left (d 0 0+2) (Nat.succ_le_succ a)
  unfold time at w
  nlinarith

theorem Pair.stableA (u : Pair d e) (w : time d x ≤ m) : d m x = settled d x := by
  obtain ⟨i,j,rfl,h⟩ := u.front m
  exact h.A _ le_rfl _ (h.reaches u.constA w)

theorem Pair.stableB (u : Pair d e) (w : time e y ≤ m) : e m y = settled e y := by
  obtain ⟨i,j,rfl,h⟩ := u.front m
  have z := h.swap.reaches u.constB (x := y) (by omega)
  exact h.B _ le_rfl _ z

theorem Pair.cross (u : Pair d e) (x y : ℕ) :
    (y < settled d x ↔ settled e y ≤ x) ∧
    settled d x * settled e y < (x+1)*(y+1) := by
  obtain ⟨i,j,a,h⟩ := u.front (time d x + time e y)
  have v := h.reaches u.constA (x := x) (by omega)
  have w := h.swap.reaches u.constB (x := y) (by omega)
  exact ⟨h.rect.cells x v y w,h.rect.cut x v y w⟩

theorem Pair.limit (u : Pair d e) : Step (settled d) (settled e) := by
  intro i j
  let n := time d i + time e j
  have a : area (d n) (i+1) = area (settled d) (i+1) := by
    apply sum_congr rfl
    intro x hx
    have b : time d x ≤ time d i :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hx)))
    exact u.stableA (b.trans (Nat.le_add_right _ _))
  have b : area (e n) j = area (settled e) j := by
    apply sum_congr rfl
    intro x hx
    have v : time e x ≤ time e j :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (mem_range.mp hx).le)
    exact u.stableB (v.trans (Nat.le_add_left _ _))
  have c := u.1 n i j
  rw [a,b,u.stableB (show time e j ≤ n from Nat.le_add_left _ _)] at c
  exact c

end Dispersion
