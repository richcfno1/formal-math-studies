import Fill

/-! Conditional observables and the complete finite latent law for binary assignment,
binary receipt, exclusion, and assignment independent of all four potentials.
The two numbers lo and hi restrict the mass of defiers. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


structure Data (n : ℕ) where
  R : Marg n
  r : Marg n
  S : Marg n
  s : Marg n
  lo : ℝ
  hi : ℝ

structure Valid (o : Data n) : Prop where
  R : ∀ i, 0 ≤ o.R i
  r : ∀ i, 0 ≤ o.r i
  S : ∀ i, 0 ≤ o.S i
  s : ∀ i, 0 ≤ o.s i
  arm0 : total o.R + total o.s = 1
  arm1 : total o.r + total o.S = 1

structure Law (n : ℕ) where
  C : Tab n
  F : Tab n
  N : Tab n
  A : Tab n

structure Fits (o : Data n) (w : Law n) : Prop where
  c : Nonneg w.C
  f : Nonneg w.F
  nvr : Nonneg w.N
  alw : Nonneg w.A
  cR : row w.C = o.R - row w.N
  fr : row w.F = o.r - row w.N
  cS : col w.C = o.S - col w.A
  fs : col w.F = o.s - col w.A
  lo : o.lo ≤ total (row w.F)
  hi : total (row w.F) ≤ o.hi

def cost (d : Rule n) (w : Law n) := loss d w.C + loss d w.F + loss d w.N + loss d w.A

def Data.flip (o : Data n) : Data n := ⟨o.S, o.s, o.R, o.r, o.lo, o.hi⟩

def Law.flip (w : Law n) : Law n := ⟨trans w.C, trans w.F, trans w.A, trans w.N⟩

def Data.u (o : Data n) : Marg n := fun i => min (o.R i) (o.r i)
def Data.v (o : Data n) : Marg n := fun i => min (o.S i) (o.s i)

variable {o : Data n} {w : Law n} {d : Rule n}

theorem Valid.flip (h : Valid o) : Valid o.flip :=
  ⟨h.S,h.s,h.R,h.r,(add_comm _ _).trans h.arm1,(add_comm _ _).trans h.arm0⟩

theorem Fits.flip (h : Fits o w) : Fits o.flip w.flip :=
  ⟨fun i j => h.c j i, fun i j => h.f j i, fun i j => h.alw j i, fun i j => h.nvr j i,
    h.cS, h.fs, h.cR, h.fr, h.lo.trans_eq (total_row _), (total_row _).symm.trans_le h.hi⟩

theorem Valid.u (h : Valid o) (i : Level n) : 0 ≤ o.u i := le_min (h.R i) (h.r i)
theorem Valid.v (h : Valid o) (i : Level n) : 0 ≤ o.v i := le_min (h.S i) (h.s i)

theorem Fits.mass (h : Fits o w) (ho : Valid o) :
    total (row w.C) + total (row w.F) + total (row w.N) + total (col w.A) = 1 := by
  rw [h.cR, total_row w.F, h.fs, total_sub, total_sub]
  linarith [ho.arm0]

theorem Fits.N (h : Fits o w) : Part o.u (row w.N) := by
  have h₁ := row_nn h.c
  have h₂ := row_nn h.f
  rw [h.cR] at h₁
  rw [h.fr] at h₂
  exact fun i => ⟨row_nn h.nvr i, le_min (sub_nonneg.mp (h₁ i)) (sub_nonneg.mp (h₂ i))⟩

theorem Fits.A (h : Fits o w) : Part o.v (col w.A) := h.flip.N

theorem Fits.cost_nn (h : Fits o w) (d : Rule n) : 0 ≤ cost d w :=
  add_nonneg (add_nonneg (add_nonneg (loss_nn h.c d) (loss_nn h.f d))
    (loss_nn h.nvr d)) (loss_nn h.alw d)

theorem Fits.cost_flip (h : Fits o w) (ho : Valid o) (hd : ValidRule d) :
    cost d w + cost (rev d) w.flip = 1 := by
  unfold cost Law.flip
  dsimp only
  linarith [h.mass ho, total_row w.A, loss_flip w.C hd, loss_flip w.F hd,
    loss_flip w.N hd, loss_flip w.A hd]

theorem never_le {t : Tab n} (h : Nonneg t) {d : Rule n} (hd : ValidRule d) :
    post (row t) (edge n d) ≤ loss d t := by
  rw [post, total, pre, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [sub_self]; exact pre_nn (h i) _
  next he =>
    have := edge_spec hd i
    rw [sub_zero]
    exact (pre_full (t i)).symm.trans_le (pre_mono (h i) (by omega))

theorem always_le {t : Tab n} (h : Nonneg t) {d : Rule n} (hd : ValidRule d) : pre (col t) (d 0) ≤ loss d t := by
  rw [pre_col]
  exact sum_le_sum fun i _ => pre_mono (h i) (hd.mono (Fin.zero_le _))

def extreme (p : Marg n) (j : Level n) : Tab n := fun i k => if k = j then p i else 0

theorem extreme_nn {p : Marg n} (hp : ∀ i, 0 ≤ p i) (j : Level n) :
    Nonneg (extreme p j) := by
  intro i k
  unfold extreme; split <;> simp [hp i]

theorem extreme_row (p : Marg n) (j : Level n) : row (extreme p j) = p := by
  funext i; simp [row, total, extreme]

theorem never_attain (p : Marg n) {d : Rule n} (hd : ValidRule d) :
    loss d (extreme p (Fin.last n)) = post p (edge n d) := by
  rw [loss, post, total, pre, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < edge n d
  · rw [ite_eq_left hi, sub_self]
    have := edge_spec hd i
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = Fin.last n
    · subst j
      simp [show ¬ n < d i by omega]
    · simp [extreme, hj]
  · rw [ite_eq_right hi, sub_zero]
    have := edge_spec hd i
    have he : pre (extreme p (Fin.last n) i) (d i) = row (extreme p (Fin.last n)) i := by
      exact sum_congr rfl fun j _ => ite_eq_left (by omega)
    rw [he, extreme_row]

theorem always_attain (p : Marg n) (d : Rule n) :
    loss d (trans (extreme p 0)) = pre p (d 0) := by
  rw [loss, sum_eq_single (0 : Level n)]
  · simp [trans, extreme, pre]
  · intro i _ h
    simp [pre, trans, extreme, h]
  · simp

end IV
