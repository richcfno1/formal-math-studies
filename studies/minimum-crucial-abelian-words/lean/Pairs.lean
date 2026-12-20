import Sheet
namespace Minimum
namespace Sheet
variable {R : Type} [DecidableEq R] (S : Sheet R) {i j : R}

theorem direction (ne : i≠j) : S.M i j*S.y i < S.M i i*S.y j ∨
    S.M j i*S.y j < S.M j j*S.y i := by
  by_contra hn
  have a : S.M i i*S.y j ≤ S.M i j*S.y i := le_of_not_gt (fun h => hn (.inl h))
  have b : S.M j j*S.y i ≤ S.M j i*S.y j := le_of_not_gt (fun h => hn (.inr h))
  have g := Nat.mul_le_mul a b
  have u := Nat.mul_lt_mul_of_pos_right (S.det i j ne)
    (Nat.mul_pos (S.yp i) (S.yp j))
  linarith only [g,u]

theorem distinct_aux (hb : 0<S.b i) (ne : i≠j) (ey : S.y i=S.y j) :
    S.M i i ≤ S.M i j := by
  have a := (S.bounds hb i).2
  simp only [tick,ite_true,ey] at a
  have b := (S.other hb ne).1
  have m := S.mono i i
  have lim := S.high j
  have g := S.gap
  have c := S.limit i
  have d := S.big
  by_contra hn
  have t := Nat.mul_le_mul_left S.B (show S.M i j+1 ≤ S.M i i by omega)
  have z : S.M i j+1=S.B := by nlinarith
  have yb : S.y j=S.B := by omega
  have mb : S.M i i=S.B := by omega
  rw [yb,mb] at a
  by_cases e : S.b i = S.B
  · rw [yb,e] at b
    nlinarith
  · have f := Nat.mul_le_mul_right S.B (show S.b i+1 ≤ S.B by omega)
    nlinarith

theorem distinct (hi : 0<S.b i) (hj : 0<S.b j) (ne : i≠j) : S.y i≠S.y j := by
  intro e
  have g := Nat.mul_le_mul (S.distinct_aux hi ne e) (S.distinct_aux hj ne.symm e.symm)
  exact (Nat.not_le_of_lt (S.det i j ne)) g

theorem directed_sum (ne : i≠j) (hb : 0<S.b i)
    (D : S.M i j*S.y i < S.M i i*S.y j) : S.B ≤ S.y i+S.y j := by
  by_contra hn
  let t := S.y i + S.y j
  let s := S.M i i + S.M i j
  have hs := S.pos i
  have hp := S.yp i
  have ua := S.mono i i
  have ub := S.mono i j
  have g := S.gap
  have lc : ¬s*S.B<t*S.b i := by
    intro lt
    have f := S.lower i j t s (by unfold t; omega) (by unfold t; omega)
      (by unfold s; omega) (by unfold s; omega) lt
    unfold t s at f
    simp [tick,ne] at f
    nlinarith
  have h := (S.bounds hb i).2
  simp [tick] at h
  have z : S.b i*S.y j ≤ S.B*S.M i j+1 := by
    unfold t s at lc
    nlinarith
  have a := Nat.mul_le_mul_right (S.y j) h
  have c := Nat.mul_le_mul_right (S.y i) z
  have m := Nat.mul_le_mul_left S.B
    (show S.M i j*S.y i+1 ≤ S.M i i*S.y j from D)
  linarith only [a,c,m,hn]

theorem pair_sum (ne : i≠j) : S.B ≤ S.y i+S.y j := by
  by_cases a : S.b i=0
  · rw [(S.zero a).2.1]; omega
  by_cases b : S.b j=0
  · rw [(S.zero b).2.1]; omega
  rcases S.direction ne with h|h
  · exact S.directed_sum ne (Nat.pos_of_ne_zero a) h
  · rw [Nat.add_comm]
    exact S.directed_sum ne.symm (Nat.pos_of_ne_zero b) h

/-- A nonterminal column with no deviation from the upper ratio. -/
def Flat (i : R) : Prop := ∀ j, S.B*S.M i j=S.b i*S.y j

theorem flat_unique (fi : S.Flat i) (fj : S.Flat j) : i=j := by
  by_contra ne
  have a := Nat.mul_lt_mul_of_pos_left (S.det i j ne)
    (Nat.mul_pos (show 0<S.B by have := S.big; omega) (show 0<S.B by have := S.big; omega))
  have b := congrArg₂ (· * ·) (fi i) (fj j)
  have c := congrArg₂ (· * ·) (fi j) (fj i)
  linarith only [a,b,c]

theorem flat_max (h : S.b i=S.B) : S.Flat i := by
  intro j
  have f := S.mono i j
  have y := S.high j
  have e := S.gap
  have g := S.big
  have u := (S.bounds (i:=i) (by omega) j).1
  rw [h] at u ⊢
  rw [e] at u
  suffices S.M i j=S.y j by rw [this]
  by_contra hn
  have := Nat.mul_le_mul_left S.B (show S.M i j+1≤S.y j by omega)
  nlinarith

theorem last_strong (h : S.tau=S.B) (ne : i≠j) (hb : 0<S.b i) :
    S.b i=S.B := by
  by_contra hn
  have := S.limit i
  have e (r : R) := Nat.le_antisymm (S.lastCase h i hb (by omega) r)
    (S.bounds hb r).1
  have x := e i
  have z := e j
  simp [tick] at x
  simp [tick,ne] at z
  have dk : S.k ∣ S.y j := by
    have a := congrArg (· * S.y j) x
    have b := congrArg (· * S.y i) z
    have eq : S.k * (S.M i j*S.y i) + S.y j = S.k * (S.M i i*S.y j) := by
      linarith only [a,b]
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
      (eq.symm ▸ Nat.dvd_mul_right _ _)
  exact (Nat.not_le_of_lt (S.yk j)) (Nat.le_of_dvd (S.yp j) dk)

end Sheet
end Minimum
