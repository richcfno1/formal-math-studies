import Bands

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

def outside (g : Palette) (N : Node) (u v : ℕ) : Bool :=
  ((u*N.L.a + v*N.R.a) % g.a != 0 || (u*N.L.b + v*N.R.b) % g.M != 0)

/-- At a fixed u only two candidate integers v survive the angular test.
The first conjunct verifies the required width of the enclosure. -/
def rowOK (g : Palette) (N : Node) (I : Band) (u : ℕ) : Bool :=
  let v := u*I.l/I.a
  (u*I.r ≤ (v+1)*I.b) && outside g N u v && outside g N u (v+1)

def sweep (g : Palette) (N : Node) (I : Band) : ℕ → Bool
  | 0 => true
  | u+1 => rowOK g N I (u+1) && sweep g N I u

def bound (g : Palette) (I : Band) := max (2*g.D) (g.D*I.a/I.l)

def scan (g : Palette) (N : Node) (I : Band) : Bool :=
  0 < I.l && I.r < I.b && sweep g N I (bound g I)

theorem row_of_sweep {g : Palette} {N : Node} {I : Band} {n u : ℕ}
    (s : sweep g N I n) (h : 0 < u) (e : u ≤ n) : rowOK g N I u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at s
    rcases le_or_gt u n with k|k
    · exact ih s.2 k
    · rw [show u=n+1 by omega]
      exact s.1

theorem out_of_lat {g : Palette} {N : Node} {u v : ℕ}
    (l : N.lattice g u v) : outside g N u v = false := by
  simp [outside,Nat.mod_eq_zero_of_dvd l.1,Nat.mod_eq_zero_of_dvd l.2]

theorem exclude {g : Palette} {N : Node} {I : Band} {z : ℝ} {u v : ℕ}
    (h : I.mem z) (s : rowOK g N I u) (gap : |(u : ℝ)*z - v| < 1)
    (lat : N.lattice g u v) : False := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at s
  let a := u*I.l/I.a
  obtain ⟨⟨p,q⟩,r⟩ := s
  obtain ⟨A,B,_,_,L,H⟩ := h
  have low : (a : ℝ) ≤ (u : ℝ)*z := by
    have e : (a : ℝ)*I.a ≤ (u : ℝ)*I.l := by
      exact_mod_cast Nat.div_mul_le_self (u*I.l) I.a
    exact le_of_mul_le_mul_right (a:=(I.a : ℝ))
      (by linarith [mul_le_mul_of_nonneg_left L (Nat.cast_nonneg u)]) (by positivity)
  have high : (u : ℝ)*z ≤ a + (1:ℝ) := by
    have e : (u : ℝ)*I.r ≤ ((a : ℝ)+1)*I.b := by exact_mod_cast p
    exact le_of_mul_le_mul_right (a:=(I.b : ℝ))
      (by linarith [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg u)]) (by positivity)
  obtain ⟨x,y⟩ := abs_lt.mp gap
  have e : a ≤ v := by
    by_contra! k
    have : (v : ℝ)+1 ≤ a := by exact_mod_cast k
    linarith
  have f : v ≤ a+1 := by
    by_contra! k
    have : (a : ℝ)+1+1 ≤ v := by exact_mod_cast k
    linarith
  have b := out_of_lat lat
  rcases (show v = a ∨ v = a+1 by omega) with t|t
  · rw [t,q] at b
    contradiction
  · rw [t,r] at b
    contradiction

def Dominates (g : Palette) (N K : Node) : Prop :=
  ∀ u v, N.lattice g u v → K.lattice g u v

theorem scan_sound {g : Palette} {N K : Node} {I : Band} {z : ℝ}
    (h : I.mem z) (s : scan g K I) (ref : Dominates g N K) :
    N.safe g z ∧ 0 < z ∧ z < 1 := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at s
  obtain ⟨⟨P,R⟩,s⟩ := s
  have ⟨A,B,_,_,L,H⟩ := h
  have pos : 0 < z := by
    have : (0 : ℝ) < I.l := by exact_mod_cast P
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg I.a) e]
  have small : z < 1 := by
    have : (I.r : ℝ) < I.b := by exact_mod_cast R
    by_contra! e
    nlinarith
  refine ⟨?_,pos,small⟩
  intro u v hu _ lat gap
  have large : bound g I < u := by
    by_contra! e
    exact exclude h (row_of_sweep s hu e) gap (ref _ _ lat)
  rw [bound,max_lt_iff] at large
  have vD : g.D ≤ v := by
    by_contra! k
    have a : (v : ℝ)+1 ≤ g.D := by exact_mod_cast k
    have b := (Nat.div_lt_iff_lt_mul P).mp large.2
    have w : (g.D : ℝ)*I.a < (u : ℝ)*I.l := by exact_mod_cast b
    have b' : (u : ℝ)*z < g.D := by linarith [(abs_lt.mp gap).2]
    linarith [mul_lt_mul_of_pos_right b' (by positivity : 0 < (I.a : ℝ)),
      mul_le_mul_of_nonneg_left L (Nat.cast_nonneg u)]
  apply le_trans (Nat.mul_le_mul_left g.D (Nat.sub_le _ _))
  unfold ulen
  nlinarith [Nat.mul_le_mul_right N.L.len large.1.le,Nat.mul_le_mul_right N.R.len vD]

end Node

end
end Balance
