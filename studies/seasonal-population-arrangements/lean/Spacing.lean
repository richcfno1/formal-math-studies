import Rigidity

/-!
# Extremizers subject to a minimum spacing

The spike schedule has a single long gap. Its cyclic shifts span the
simplex cut out by lower bounds on all gaps.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def spike (m a s : ℕ) [NeZero m] (i : ZMod m) : ℕ :=
  a + if i=0 then s else 0

def constant (m b : ℕ) (_ : ZMod m) : ℕ := b

theorem spike_floor (m a s : ℕ) [NeZero m] (i : ZMod m) :
    a ≤ spike m a s i := Nat.le_add_right _ _

theorem spike_timing (m s : ℕ) [NeZero m] (ha : 1≤a) :
    Timing (spike m a s) (m*a+s) := by
  refine ⟨fun i => ha.trans (spike_floor _ _ _ i),?_⟩
  simp [spike,sum_add_distrib,ZMod.card]

theorem constant_timing (m : ℕ) [NeZero m] (hb : 1≤b) :
    Timing (constant m b) (m*b) :=
  ⟨fun _ => hb,by simp [constant,ZMod.card]⟩

theorem mechanical_floor (m a s : ℕ) [NeZero m] (i : ZMod m) :
    a ≤ mechanical m (m*a+s) i := by
  have hi := floor_window (i.val*(m*a+s)) (m*a+s) m
  have ht : a ≤ (m*a+s)/m := (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr
    (by rw [mul_comm];exact Nat.le_add_right _ _)
  rw [mechanical,add_mul,one_mul]
  omega

theorem constant_smoother (hg : Timing g (m*b)) : Smoother (constant m b) g := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  refine ⟨fun _ => 1/m,⟨fun _ => (one_div_pos.mpr hp).le,?_⟩,fun i => ?_⟩
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  · have he : ∑ j, (g (i-j):ℝ) = ∑ j, (g j:ℝ) :=
      Fintype.sum_equiv (Equiv.subLeft i) _ _ fun _ => rfl
    rw [mixture,← mul_sum,he,← Nat.cast_sum,hg.2,Nat.cast_mul,
      ← mul_assoc,one_div_mul_cancel hp.ne',one_mul,constant]

theorem slack_total (hg : Timing g (m*a+s)) :
    ∑ i, ((g i:ℝ)-a) = s := by
  rw [sum_sub_distrib,← Nat.cast_sum,hg.2,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  push_cast
  ring

theorem spike_vector {c : ZMod m → ℝ} (hc : ShiftMean c) (a s : ℕ) (i : ZMod m) :
    mixture c (fun j => spike m a s j) i = a + c i * s := by
  simp [mixture,spike,sub_eq_zero,mul_add,sum_add_distrib,← sum_mul,hc.2]

theorem spike_smoother (hg : Timing g (m*a+s)) (hl : ∀ i, a≤g i) :
    Smoother g (spike m a s) := by
  have ht := slack_total hg
  have hf (i) : 0 ≤ (g i:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hl i)
  by_cases hz : s=0
  · rw [hz,Nat.cast_zero] at ht
    refine rotation_smooth ⟨0,fun i => ?_⟩
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hf i)).mp ht i (mem_univ i)
    have hh' : g i=a := by exact_mod_cast sub_eq_zero.mp hh
    simp [hh',spike,hz]
  · have hs : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    let c : ZMod m → ℝ := fun j => ((g j:ℝ)-a)/s
    have hc : ShiftMean c := by
      refine ⟨fun j => div_nonneg (hf j) hs.le,?_⟩
      simp only [c,div_eq_mul_inv,← sum_mul,ht,mul_inv_cancel₀ hs.ne']
    refine ⟨c,hc,fun i => ?_⟩
    rw [spike_vector hc]
    unfold c
    rw [div_mul_cancel₀ _ hs.ne']
    ring

theorem spike_comparison (ha : Level r A) (ha' : 1≤a) (hg : Timing g (m*a+s))
    (hl : ∀ i, a≤g i) :
    mean r A g ≤ mean r A (spike m a s) ∧
    (mean r A g = mean r A (spike m a s) ↔ Rotation g (spike m a s)) ∧
    reciprocal r A g 2 ≤ reciprocal r A (spike m a s) 2 ∧
    (reciprocal r A g 2 = reciprocal r A (spike m a s) 2 ↔ Rotation g (spike m a s)) := by
  have hs := spike_smoother hg hl
  have hh := spike_timing m s ha'
  refine ⟨mean_order ha hg hh hs,mean_rigid ha hg hh hs,?_,?_⟩
  · rw [← sub_nonneg,reciprocal_delta ha hg hh]
    exact sub_nonneg.mpr (moment_order ha.1 hg hh hs)
  · rw [← moment_rigid ha.1 hg hh hs]
    simp only [reciprocal_two ha hh,reciprocal_two ha hg,add_right_inj]

theorem constant_comparison (ha : Level r A) (hb : 1≤b) (hg : Timing g (m*b)) :
    mean r A (constant m b) ≤ mean r A g ∧
    (mean r A (constant m b) = mean r A g ↔ ∀ i, g i=b) := by
  have hs := constant_smoother hg
  have hh := constant_timing m hb
  refine ⟨mean_order ha hh hg hs,?_⟩
  rw [mean_rigid ha hh hg hs]
  constructor
  · intro he i
    obtain ⟨j,hj⟩ := rotation_symm he
    exact hj i
  · intro he
    exact ⟨0,fun i => (he _).symm⟩


end
end Season
