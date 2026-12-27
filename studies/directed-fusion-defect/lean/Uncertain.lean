import Uniform

noncomputable section
namespace Fusion
variable {ι : Type*}

structure Band (ι : Type*) where
  lo : Graph ι
  hi : Graph ι
  ordered : lo.w ≤ hi.w

namespace Band
variable (B : Band ι) (i j : ι)
def admits (H : Graph ι) := B.lo.w ≤ H.w ∧ H.w ≤ B.hi.w

open Classical in
def hostile : Graph ι where
  w a b := if a = j ∨ b = i then B.hi.w a b else B.lo.w a b
  pos a b := by split; exact B.hi.pos _ _; exact B.lo.pos _ _

theorem member : B.admits (B.hostile i j) := by
  classical
  constructor
  · intro a b
    simp only [hostile]
    split
    · exact B.ordered _ _
    exact le_rfl
  intro a b
  simp only [hostile]
  split
  · exact le_rfl
  exact B.ordered _ _

variable (M : Mass ι) {H : Graph ι}

theorem term_min (hne : i ≠ j) (h : B.admits H) (k : ι) :
    term M (B.hostile i j) i j k ≤ term M H i j k := by
  have hi := M.pos i
  have hj := M.pos j
  have he : (B.hostile i j).w i j ≤ H.w i j := by
    simpa [hostile,hne,hne.symm] using h.1 i j
  unfold term
  split
  · exact div_le_div_of_nonneg_right he hj.le
  split
  · exact div_le_div_of_nonneg_right he hi.le
  rename_i a b
  simp only [below,above,hostile,hne,hne.symm,a,b,or_self,or_true,true_or,↓reduceIte]
  exact min_le_min (sub_le_sub (div_le_div_of_nonneg_right (h.1 i k) hi.le)
    (div_le_div_of_nonneg_right (h.2 j k) hj.le))
    (sub_le_sub (div_le_div_of_nonneg_right (h.1 k j) hj.le)
    (div_le_div_of_nonneg_right (h.2 k i) hi.le))

variable [Fintype ι]

theorem worst (hne : i ≠ j) (h : B.admits H) :
    margin M (B.hostile i j) i j ≤ margin M H i j :=
  Finset.sum_le_sum fun k _ => B.term_min i j M hne h k

theorem robust_pair (A : Band ι) :
    (∀ G, A.admits G → ∀ F, B.admits F → exactPair M G F) ↔
      ∀ a b, edge A.hi a b → 0 ≤ margin M (B.hostile a b) a b := by
  constructor
  · intro h a b he
    have ht := h A.hi ⟨A.ordered,le_rfl⟩ _ (B.member a b)
    exact (pair_iff M _ _).mp ht a b he
  intro checks G hG F hF
  apply (pair_iff M G F).mpr
  intro a b e
  exact le_trans (checks a b ⟨e.1,e.2.trans_le (add_le_add (hG.2 a b) (hG.2 b a))⟩)
    (B.worst a b M e.1 hF)
end Band

end Fusion
