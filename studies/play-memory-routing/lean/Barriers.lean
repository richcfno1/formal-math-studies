import Routing

noncomputable section
namespace Memory
variable {ι : Type*}

/-- Each planned leg fits directionally inside a disjoint block of actual motion. -/
inductive Traces : ℝ → List ℝ → ℝ → List ℝ → Prop
  | empty {x y w} : Traces x [] y w
  | block {x z zs y a u v}
      (he : (y ≤ x ∧ x < z ∧ z ≤ a) ∨ (a ≤ z ∧ z < x ∧ x ≤ y))
      (tail : Traces z zs a v) : Traces x (z :: zs) y (u ++ a :: v)

namespace Bank
variable {R : Bank ι}
namespace Tube
variable (T : R.Tube) {p q : ι → ℝ} {i j : ι} {x y : ℝ}

def ahead (p : ι → ℝ) (x : ℝ) (q : ι → ℝ) (y : ℝ) :=
  ∀ i, (p i < T.l i → q i < T.l i ∧ y ≤ x) ∧ (T.u i < p i → T.u i < q i ∧ x ≤ y)

theorem equal (p : ι → ℝ) (x : ℝ) : T.ahead p x p x :=
  fun _ => ⟨fun h => ⟨h,le_rfl⟩,fun h => ⟨h,le_rfl⟩⟩

theorem past_up (hp : R.regular p) (h : p i < T.l i) (hm : T.first p i)
    (hy : T.high i ≤ y) (q : ι → ℝ) :
    T.ahead (R.step p (T.high i)) (T.high i) (R.step q y) y := by
  intro j
  rcases le_total (R.r i) (R.r j) with hr|hr
  · obtain ⟨ha,hb⟩ := T.outer_up hp h hm hr
    exact ⟨fun e => False.elim (e.not_ge ha),fun e => False.elim (e.not_ge hb)⟩
  obtain ⟨ha,hb⟩ := T.inner_up hp h hr
  rw [ha]
  refine ⟨fun e => False.elim (e.not_ge hb),fun e => ⟨?_,hy⟩⟩
  linarith only [e,hy,(R.seat q y j).1]

theorem past_down (hp : R.regular p) (h : T.u i < p i) (hm : T.first p i)
    (hy : y ≤ T.low i) (q : ι → ℝ) :
    T.ahead (R.step p (T.low i)) (T.low i) (R.step q y) y := by
  intro j
  rcases le_total (R.r i) (R.r j) with hr|hr
  · obtain ⟨ha,hb⟩ := T.outer_down hp h hm hr
    exact ⟨fun e => False.elim (e.not_ge ha),fun e => False.elim (e.not_ge hb)⟩
  obtain ⟨ha,hb⟩ := T.inner_down hp h hr
  rw [ha]
  refine ⟨fun e => ⟨?_,hy⟩,fun e => False.elim (e.not_ge hb)⟩
  linarith only [e,hy,(R.seat q y j).2]

theorem force_up (h : q i < T.l i) {w : List ℝ} (he : T.done (R.run q w)) :
    ∃ u a v, w = u ++ a :: v ∧ T.high i ≤ a := by
  induction w generalizing q with
  | nil => exact False.elim (h.not_ge (he.1 i))
  | cons b w ih =>
    by_cases hb : T.high i ≤ b
    · exact ⟨[],b,w,rfl,hb⟩
    have hh : R.step q b i < T.l i := by
      unfold high at hb
      exact lt_of_le_of_lt (min_le_right ..) (max_lt (by linarith) h)
    obtain ⟨u,a,v,hw,ha⟩ := ih hh he
    exact ⟨b::u,a,v,by rw [hw]; rfl,ha⟩

theorem force_down (h : T.u i < q i) {w : List ℝ} (he : T.done (R.run q w)) :
    ∃ u a v, w = u ++ a :: v ∧ a ≤ T.low i := by
  induction w generalizing q with
  | nil => exact False.elim (h.not_ge (he.2 i))
  | cons b w ih =>
    by_cases hb : b ≤ T.low i
    · exact ⟨[],b,w,rfl,hb⟩
    have hh : T.u i < R.step q b i := by
      unfold low at hb
      exact lt_min (by linarith) (h.trans_le (le_max_right ..))
    obtain ⟨u,a,v,hw,ha⟩ := ih hh he
    exact ⟨b::u,a,v,by rw [hw]; rfl,ha⟩

end Tube
end Bank
end Memory
