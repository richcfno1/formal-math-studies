import Play

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Bank
variable {R : Bank ι}

namespace Tube
variable (T : R.Tube) {p q : ι → ℝ} {i j : ι} {x y : ℝ}

def good (p : ι → ℝ) (i : ι) := T.l i ≤ p i ∧ p i ≤ T.u i
def done (p : ι → ℝ) := T.l ≤ p ∧ p ≤ T.u
def first (p : ι → ℝ) (i : ι) := ∀ j, R.r i < R.r j → T.good p j
def high (i : ι) := T.l i + R.r i
def low (i : ι) := T.u i - R.r i

theorem good_iff : T.done p ↔ ∀ i, T.good p i :=
  ⟨fun h k => ⟨h.1 k,h.2 k⟩,fun h => ⟨fun k => (h k).1,fun k => (h k).2⟩⟩

theorem cone (hr : R.r j ≤ R.r i) :
    T.l i - T.l j ≤ R.r i - R.r j ∧ T.l j - T.l i ≤ R.r i - R.r j ∧
    T.u i - T.u j ≤ R.r i - R.r j ∧ T.u j - T.u i ≤ R.r i - R.r j := by
  simpa only [abs_sub_comm (R.r j),abs_of_nonneg (sub_nonneg.mpr hr)] using
    And.intro (T.lo i j) (And.intro (T.lo j i) (And.intro (T.hi i j) (T.hi j i)))

theorem above (hs : R.seated x p) (h : p i < T.l i) : x < T.high i := by
  unfold high
  linarith only [h,(hs i).1]

theorem below (hs : R.seated x p) (h : T.u i < p i) : T.low i < x := by
  unfold low
  linarith only [h,(hs i).2]

theorem inner_up (hp : R.regular p) (h : p i < T.l i) (hr : R.r j ≤ R.r i) :
    R.step p (T.high i) j = T.high i - R.r j ∧ T.l j ≤ T.high i - R.r j := by
  have hh := hp j i
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr)] at hh
  unfold high
  exact ⟨R.ascent _ _ (by linarith),by linarith only [(T.cone hr).2.1]⟩

theorem inner_down (hp : R.regular p) (h : T.u i < p i) (hr : R.r j ≤ R.r i) :
    R.step p (T.low i) j = T.low i + R.r j ∧ T.low i + R.r j ≤ T.u j := by
  have hh := hp i j
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hh
  unfold low
  exact ⟨R.descent _ _ (by linarith),by linarith only [(T.cone hr).2.2.1]⟩

theorem outer_up (hp : R.regular p) (h : p i < T.l i) (hm : T.first p i)
    (hr : R.r i ≤ R.r j) : T.good (R.step p (T.high i)) j := by
  rcases hr.eq_or_lt with he|hlt
  · have he' := T.inner_up hp h he.ge
    rw [good,he'.1]
    exact ⟨he'.2,by unfold high; linarith only [he,(T.cone he.le).2.1,T.ok j]⟩
  obtain ⟨ha,hb⟩ := hm j hlt
  unfold good step high
  have hh := T.cone hlt.le
  exact ⟨le_min (by linarith only [hh.1,R.pos i]) (ha.trans (le_max_right ..)),
    (min_le_right ..).trans (max_le (by linarith only [hh.2.1,T.ok j]) hb)⟩

theorem outer_down (hp : R.regular p) (h : T.u i < p i) (hm : T.first p i)
    (hr : R.r i ≤ R.r j) : T.good (R.step p (T.low i)) j := by
  rcases hr.eq_or_lt with he|hlt
  · have he' := T.inner_down hp h he.ge
    rw [good,he'.1]
    exact ⟨by unfold low; linarith only [he,(T.cone he.le).2.2.1,T.ok j],he'.2⟩
  obtain ⟨ha,hb⟩ := hm j hlt
  unfold good step low
  have hh := T.cone hlt.le
  exact ⟨le_min (by linarith only [hh.2.2.1,T.ok j]) (ha.trans (le_max_right ..)),
    (min_le_right ..).trans (max_le (by linarith only [hh.2.2.2,R.pos i]) hb)⟩

end Tube
end Bank
end Memory
