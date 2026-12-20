import Angles

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

def width (N : Node) (t : ℝ) : ℝ := N.L.len + N.R.len*t

def Resistant (g : Palette) (N : Node) (t : ℝ) (u v : ℕ) : Prop :=
  40*(g.D : ℝ)*N.width t ≤ 16*(N.ulen u v : ℝ) * |(u : ℝ)*t-v|

theorem base_estimate {Q S u v z : ℝ} (l : 0 ≤ Q) (r : 0 ≤ S) (b : Q ≤ 3*S)
    (u0 : 0 ≤ u) (uv : u ≤ v) (t0 : 0 ≤ z) (t1 : 4*z ≤ 3) :
    (u+v)^2*(Q+S*z) ≤ 16*(u*Q+v*S) * |u*z-v| := by
  have v0 := u0.trans uv
  have p := add_nonneg l (mul_nonneg r t0)
  have a : (3*u+v)*(Q+S*z) ≤ 4*(u*Q+v*S) := by
    have h := mul_nonneg (sub_nonneg.mpr uv) (sub_nonneg.mpr b)
    have w := mul_nonneg (mul_nonneg (show 0 ≤ 3*u+v by linarith) r)
      (show 0 ≤ 1-z by linarith)
    linarith
  have c : 4*v-3*u ≤ 4*|u*z-v| := by
    linarith [neg_le_abs (u*z-v),mul_le_mul_of_nonneg_left t1 u0]
  have e : (u+v)^2 ≤ (3*u+v)*(4*v-3*u) := by
    linarith [mul_nonneg (sub_nonneg.mpr uv) (show 0 ≤ 3*v+10*u by linarith)]
  have w := mul_le_mul a c (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_right e p]

theorem exit_bound {g : Palette} {N : Node} {t : ℝ} {u v : ℕ}
    (h : Choice g N t) (uv : u ≤ v) (u0 : 0 < u)
    (lat : N.lattice g u v) : Resistant g N t u v := by
  have a : 40*(g.D : ℝ) ≤ ((u : ℝ)+v)^2 := by
    exact_mod_cast h.ready.wide.1 u v lat u0 (u0.trans_le uv)
  have tz : 0 ≤ t := by linarith [h.low]
  unfold Resistant width ulen
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right a (by positivity)) ?_
  exact base_estimate (by positivity) (by positivity)
    (by exact_mod_cast h.ready.left) (by positivity) (by exact_mod_cast uv) tz h.high

theorem resistant_back {g : Palette} {N : Node} {t : ℝ} {u v : ℕ} {b : Bool}
    (t0 : 0 < t) (h : Resistant g (N.step b) t u v) :
    Resistant g N (branch b t) (u+v) (if b then u else v) := by
  have eq : (N.step b).width t = (1+t)*N.width (branch b t) := by
    have ht : 0 < 1+t := by positivity
    cases b <;> simp only [width,branch,step,Bool.false_eq_true,↓reduceIte,Ray.len_plus]
    all_goals push_cast; field_simp; ring
  have dis : |(u : ℝ)*t-v| =
      (1+t)*|((u+v : ℕ) : ℝ)*branch b t - ((if b then u else v : ℕ) : ℝ)| := by
    have ht : 0 < 1+t := by positivity
    rw [← abs_of_pos ht,← abs_mul]
    cases b
    · change _ = |(1+t)*(((u+v : ℕ) : ℝ)*(t/(1+t))-(v : ℝ))|
      congr 1
      push_cast
      field_simp
      ring
    · change _ = |(1+t)*(((u+v : ℕ) : ℝ)*(1/(1+t))-(u : ℝ))|
      rw [← abs_neg ((u : ℝ)*t-v)]
      congr 1
      push_cast
      field_simp
      ring
  unfold Resistant at h ⊢
  rw [eq,dis,up_len] at h
  exact le_of_mul_le_mul_left (a:=1+t) (by linarith) (by positivity)

namespace Sound

variable {g : Palette} (s : Sound g)

theorem resist {w : State g} {t : ℝ} (lim : s.limit w t) (u v : ℕ) (u0 : 0 < u)
    (v0 : 0 < v) (lat : w.val.lattice g u v) : Resistant g w.val t u v := by
  have aux (m : ℕ) (w : State g) (t : ℝ) (lt : s.limit w t)
      (x y : ℕ) (len : x+y = m) (hx : 0 < x) (hy : 0 < y)
      (xy : w.val.lattice g x y) : Resistant g w.val t x y := by
    induction m using Nat.strong_induction_on generalizing w t x y with
    | ind m ih =>
      rcases le_or_gt x y with e|e
      · exact exit_bound (s.range lt) e hx xy
      obtain ⟨t',h',rfl⟩ := s.tail lt
      have t0 : 0 < t' := by linarith [s.low h']
      have alt (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (sum : a+b=x)
          (eq : (if s.dir w then a else b) = y) :
          Resistant g w.val (branch (s.dir w) t') x y := by
        have l : (s.advance w).val.lattice g a b := by
          change (w.val.step (s.dir w)).lattice g a b
          rw [up,sum,eq]
          exact xy
        have z := ih x (by omega) (s.advance w) t' h' a b sum ha hb l
        have q := resistant_back (N:=w.val) (b:=s.dir w) t0 z
        rw [sum,eq] at q
        exact q
      cases b : s.dir w
      · rw [← b]
        exact alt (x-y) y (by omega) hy (by omega) (by simp [b])
      · rw [← b]
        exact alt y (x-y) hy (by omega) (by omega) (by simp [b])
  exact aux (u+v) w t lim u v rfl u0 v0 lat

theorem full {w : State g} {t : ℝ} (lim : s.limit w t) : w.val.safe g t := by
  intro u v hu _ lat gap
  have h := s.range lim
  have t0 : 0 < t := by linarith [h.low]
  by_cases vz : v = 0
  · subst v
    have lb := w.property.wide.2 u 0 lat hu
    have u3 : 3 ≤ u := by
      by_contra! bad
      have := s.big
      nlinarith
    have u3' : (3 : ℝ) ≤ u := by exact_mod_cast u3
    push_cast at gap
    linarith [(abs_lt.mp gap).2,mul_le_mul_of_nonneg_right u3' t0.le,h.low]
  have z := s.resist lim u v hu (by omega) lat
  have lin : 2*(2*(w.val.L.len : ℝ)+w.val.R.len) ≤ 5*w.val.width t := by
    have right : (w.val.R.len : ℝ) ≤ 2*w.val.L.len := by exact_mod_cast h.ready.right
    unfold width
    nlinarith [mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg w.val.R.len)]
  have upper : (g.D : ℝ)*(2*(w.val.L.len : ℝ)+w.val.R.len) ≤ w.val.ulen u v := by
    unfold Resistant at z
    linarith [mul_le_mul_of_nonneg_left lin (Nat.cast_nonneg g.D),
      mul_le_mul_of_nonneg_left gap.le (Nat.cast_nonneg (α:=ℝ) (w.val.ulen u v))]
  exact (Nat.mul_le_mul_left g.D (Nat.sub_le _ _)).trans (by exact_mod_cast upper)

theorem chain {w : State g} {t : ℝ} (lim : s.limit w t) : Sustain g w.val t := by
  intro k
  induction k generalizing w t with
  | zero => exact ⟨by linarith [s.low lim],by linarith [(s.range lim).high]⟩
  | succ k ih =>
    obtain ⟨u,hu,e⟩ := s.tail lim
    exact ⟨s.full lim,s.dir w,u,e.symm,ih hu⟩
end Sound
end Node

end
end Balance
