import Threshold
import Waves

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

structure Row (S : Type) where
  j : S
  k : S
  a : ℝ
  b : ℝ
  strict : Prop

variable {S : Type}

def viable (u : Row S) :=
  0 < u.a ∨ 0 < u.b ∨ (u.a = 0 ∧ u.b = 0 ∧ ¬ u.strict)

def obey (x : S → ℝ) (u : Row S) :=
  cmp u.strict 0 (u.a*x u.j + u.b*x u.k)

def convertRow (u : Row S) : Rules S :=
  if h : u.a < 0 ∧ 0 < u.b then
    {⟨u.j,u.k,-u.a/u.b,u.strict, div_pos (neg_pos.mpr h.1) h.2⟩}
  else if h : u.b < 0 ∧ 0 < u.a then
    {⟨u.k,u.j,-u.b/u.a,u.strict, div_pos (neg_pos.mpr h.1) h.2⟩}
  else ∅

theorem cross {a b : ℝ} (x y : ℝ) (d : Prop) (hb : 0 < b) :
    cmp d 0 (a*x+b*y) ↔ cmp d (-a/b*x) y := by
  rw [← cmp_mul (a := d) (x := -a/b*x) hb, ← mul_assoc, mul_div_cancel₀ _ hb.ne']
  simp only [cmp]
  constructor
  · intro h
    exact ⟨by linarith [h.1],fun z => by linarith [h.2 z]⟩
  · intro h
    exact ⟨by linarith [h.1],fun z => by linarith [h.2 z]⟩

theorem row_iff {x : S → ℝ} (hx : ∀ i, 0 < x i) (u : Row S) :
    obey x u ↔ viable u ∧ ∀ e ∈ convertRow u, satisfies x e := by
  unfold obey viable convertRow
  split
  next h =>
    simp only [h.2, true_or, or_true, true_and, mem_singleton, forall_eq, satisfies]
    exact cross _ _ _ h.2
  next hn =>
    split
    next h =>
      simp only [h.2, true_or, true_and, mem_singleton, forall_eq, satisfies]
      rw [add_comm]
      exact cross _ _ _ h.2
    next hm =>
      simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      rcases lt_trichotomy u.a 0 with ha|ha|ha
      · have hb := le_of_not_gt fun hb => hn ⟨ha,hb⟩
        have h := add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos ha (hx u.j))
          (mul_nonpos_of_nonpos_of_nonneg hb (hx u.k).le)
        simp [cmp,h.not_ge,ha.ne,ha.not_gt,hb.not_gt]
      · simp only [ha,zero_mul,zero_add,lt_self_iff_false,false_or,true_and]
        rcases lt_trichotomy u.b 0 with hb|hb|hb
        · have h := mul_neg_of_neg_of_pos hb (hx u.k)
          simp [cmp,h.not_ge,hb.ne,hb.not_gt]
        · simp [hb,cmp]
        · exact iff_of_true (cmp_open _ (mul_pos hb (hx u.k))) (Or.inl hb)
      · have hb := le_of_not_gt fun hb => hm ⟨hb,ha⟩
        exact iff_of_true (cmp_open _ (add_pos_of_pos_of_nonneg (mul_pos ha (hx _))
          (mul_nonneg hb (hx _).le))) (Or.inl ha)

end WaveGain
