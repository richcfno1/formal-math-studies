import Period
import Irrational
import Rational

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


/-- Frobenius numbers exist for all tails, with bounded additive error and
    an exact limiting ratio. The bound on summands is eventually optimal. -/
def Law (a : ℝ) (p : ℕ) :=
  (∃ C : ℤ, 0<C ∧ ∀ n, IsGreatest (Gap a n) (G a n) ∧ |G a n-p*coin a n|≤C) ∧
  Slope (G a) (p*a) ∧
  (∃ N : ℕ, ∀ n≥N, ∀ x, Can a n x ↔ Small a n p x) ∧
  (∀ d : ℤ, 0≤d → ∀ n,
    (∃ B : ℤ, ∀ x, B≤x → Sparse a n p d x) ∧
    (∀ B : ℤ, ∃ x, B≤x ∧ Sparse a n p d x ∧ ¬Small a n (p-1) x)) ∧
  (∀ d : ℕ→ℤ, Sublinear d → (∀ n, 0≤d n) →
    Slope (lastGap (fun n => Sparse a n p (d n))) (p*a)) ∧
  (∃ K : ℤ, ∀ n, 0≤G a (n+1)-G a n ∧ G a (n+1)-G a n≤K)

theorem law_of_windows (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p) :
    Law a p :=
  ⟨bounds ha hp hu hl,ordinary_limit ha hp hu hl,compression ha hp hu,
    sharp_order ha hp hu hl,fun _ => spaced_limit ha hp hu hl,bounded_jumps ha hp hu hl⟩

theorem irrational_law (ha : 1<a) (hi : Irrational a) : Law a ⌈a⌉₊ := by
  obtain ⟨hu,hl⟩ := irrational_windows ha hi
  have hp : (0:ℝ)<⌈a⌉₊ := by linarith [Nat.le_ceil a]
  exact law_of_windows ha.le (by exact_mod_cast hp) hu hl

theorem shallit (ha : 1<a) (hi : Irrational a) :
    (∀ n, IsGreatest (Gap a n) (G a n)) ∧ Slope (G a) (⌈a⌉₊*a) := by
  obtain ⟨⟨_,_,h⟩,h',_⟩ := irrational_law ha hi
  exact ⟨fun n => (h n).1,h'⟩

theorem rational_law {m s : ℕ} (hs : 1<s) (hm : s<m) (h : Nat.Coprime m s) :
    Law ((m:ℝ)/s) (rationalOrder m s) ∧
    ∃ N : ℕ, ∀ n≥N, G ((m:ℝ)/s) (n+s)=G ((m:ℝ)/s) n+rationalOrder m s*(m:ℤ) := by
  obtain ⟨hu,hl⟩ := rational_windows hs hm h
  have hs' : (1:ℝ)<s := by exact_mod_cast hs
  have hm' : (s:ℝ)<m := by exact_mod_cast hm
  have h1 : ((m:ℝ)/s)≥1 := (one_le_div (by linarith)).mpr hm'.le
  have h2 : (0:ℝ)<rationalOrder m s := lt_of_lt_of_le
    (div_pos (by linarith : 0<(m:ℝ)-1) (by linarith : 0<(s:ℝ)-1)) (Nat.le_ceil _)
  have h3 : 0<rationalOrder m s := by exact_mod_cast h2
  exact ⟨law_of_windows h1 h3 hu hl,affine_period h1 h3 hu hl (rational_shift m (by omega))⟩

theorem nonintegral_law (ha : 1<a) (h : ∀ m : ℕ, a≠m) : ∃ p, Law a p := by
  by_cases hi : Irrational a
  · exact ⟨_,irrational_law ha hi⟩
  obtain ⟨q,rfl⟩ := not_not.mp hi
  have hp : 0<q.num := Rat.num_pos.mpr ((Rat.cast_pos (K:=ℝ)).mp (by linarith))
  have he : (q:ℝ)=(q.num.natAbs:ℝ)/q.den := by
    rw [Rat.cast_def]
    have hh : (q.num.natAbs:ℝ)=(q.num:ℝ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le]
    rw [hh]
  have hd := q.den_pos
  have hs : 1<q.den := by
    by_contra! hs
    apply h q.num.natAbs
    rw [he,show q.den=1 by omega]
    simp
  have hm : q.den<q.num.natAbs := by
    rw [he] at ha
    have := (one_lt_div (by positivity : 0<(q.den:ℝ))).mp ha
    exact_mod_cast this
  rw [he]
  exact ⟨_,(rational_law hs hm q.reduced).1⟩

theorem all_slopes (ha : 0<a) :
    (∀ n, BddAbove (Gap a n)) ↔
      (∀ n, IsGreatest (Gap a n) (G a n)) ∧
      (∃ p : ℕ, Slope (G a) (p*a)) := by
  constructor
  · intro hall
    rcases le_or_gt a 1 with hb|hb
    · exact ⟨fun n => (tiny_gap ha hb n).1,1,by simpa using tiny_limit ha hb⟩
    have h : ∀ m : ℕ, a≠m := by
      rintro m rfl
      have hm : 1<m := by exact_mod_cast hb
      exact integer_unbounded hm 0 (hall 0)
    obtain ⟨p,⟨_,_,hg⟩,hs,_⟩ := nonintegral_law hb h
    exact ⟨fun n => (hg n).1,p,hs⟩
  exact fun hh n => ⟨_,(hh.1 n).2⟩

end Beatty
