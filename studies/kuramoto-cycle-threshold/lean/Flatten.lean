import Arc

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {I : Type*} {S T : Finset I} {s r l : ℝ} {y : I → ℝ}

def box (l s : ℝ) (S : Finset I) (d : ℝ) :=
  Set.Icc (fun _ : I => l) (fun _ => s) ∩ {z | d ≤ ∑ i ∈ S, z i}

def angle (S : Finset I) (z : I → ℝ) := ∑ i ∈ S, arcsin (z i)
def spread (S : Finset I) (z : I → ℝ) := ∑ i ∈ S, z i ^ 2

def Best (l s : ℝ) (S : Finset I) (d : ℝ) (z : I → ℝ) :=
  z ∈ box l s S d ∧ ∀ x ∈ box l s S d, angle S z ≤ angle S x ∧
    (angle S x ≤ angle S z → spread S x ≤ spread S z)

theorem best_exists {d : ℝ} (hy : y ∈ box l s S d) : ∃ z, Best l s S d z := by
  have hc : IsCompact (box l s S d) := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_finsetSum S (fun i _ => continuous_apply i)))
  have ha : Continuous (angle S) := continuous_finsetSum S fun i _ =>
    continuous_arcsin.comp (continuous_apply i)
  have hs : Continuous (spread S) := continuous_finsetSum S fun i _ =>
    (continuous_apply i).pow 2
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn ⟨_,hy⟩ ha.continuousOn
  obtain ⟨z,⟨hz,hz'⟩,hmax⟩ := (hc.inter_right (isClosed_le ha
    (continuous_const (y := angle S w)))).exists_isMaxOn
      ⟨w,hw,show angle S w ≤ angle S w from le_rfl⟩ hs.continuousOn
  have hle : angle S z ≤ angle S w := hz'
  exact ⟨z,hz,fun x hx => ⟨hle.trans (hm hx), fun h =>
    hmax (a := x) ⟨hx,h.trans hle⟩⟩⟩

def replaceTwo (y : I → ℝ) (i j : I) (u v : ℝ) :=
  Function.update (Function.update y i u) j v

theorem update_sum {i : I} (hi : i ∈ S) (y : I → ℝ) (u : ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ S, f (Function.update y i u k)) = (∑ k ∈ S, f (y k)) - f (y i) + f u := by
  rw [← sum_erase_add _ _ hi, ← sum_erase_add S (fun k => f (y k)) hi,
    Function.update_self, add_sub_cancel_right]
  congr 1
  exact sum_congr rfl fun _ hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem replace_sum {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (y : I → ℝ) (u v : ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ S, f (replaceTwo y i j u v k)) =
      (∑ k ∈ S, f (y k)) - (f (y i) + f (y j)) + (f u + f v) := by
  rw [replaceTwo, update_sum hj, update_sum hi, Function.update_of_ne hne.symm]
  ring

theorem replacement {i j : I} {d u v : ℝ} (hy : Best l s S d y)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hu : l ≤ u) (hu' : u ≤ s) (hv : l ≤ v) (hv' : v ≤ s)
    (he : u + v = y i + y j) :
    arcsin (y i) + arcsin (y j) ≤ arcsin u + arcsin v ∧
    (arcsin u + arcsin v ≤ arcsin (y i) + arcsin (y j) →
      u^2 + v^2 ≤ (y i)^2 + (y j)^2) := by
  have hb : replaceTwo y i j u v ∈ box l s S d := by
    have hh (k : I) : l ≤ replaceTwo y i j u v k ∧ replaceTwo y i j u v k ≤ s := by
      unfold replaceTwo
      by_cases h : k = j
      · rw [h, Function.update_self]
        exact ⟨hv,hv'⟩
      rw [Function.update_of_ne h]
      by_cases h' : k = i
      · rw [h', Function.update_self]
        exact ⟨hu,hu'⟩
      rw [Function.update_of_ne h']
      exact ⟨hy.1.1.1 k, hy.1.1.2 k⟩
    refine ⟨⟨fun k => (hh k).1, fun k => (hh k).2⟩, ?_⟩
    have hs := replace_sum hi hj hne y u v (fun a => a)
    rw [he, sub_add_cancel] at hs
    exact hy.1.2.trans hs.symm.le
  have ha := replace_sum hi hj hne y u v arcsin
  have hs := replace_sum hi hj hne y u v (fun a => a^2)
  obtain ⟨h1,h2⟩ := hy.2 _ hb
  unfold angle at h1 h2
  unfold spread at h2
  rw [ha] at h1 h2
  rw [hs] at h2
  exact ⟨by linarith, fun h => by linarith [h2 (by linarith)]⟩

theorem free_unique {d : ℝ} (hy : Best l s S d y) (hl : -1 ≤ l) (hs : s ≤ 1)
    (ha : -l ≤ s) {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (hix : l < y i) (hjx : l < y j) : y i = y j := by
  have aux (i j : I) (hi : i ∈ S) (hj : j ∈ S) (hix : l < y i) (h : y i < y j) :
      False := by
    have hne : i ≠ j := fun he => h.ne (congrArg _ he)
    have hu : y j ≤ s := hy.1.1.2 j
    rcases lt_or_ge 0 (y i + y j) with hp|hn
    · exact (average_strict (hl.trans hix.le) (hu.trans hs) h hp).not_ge
        (replacement (u := (y i+y j)/2) (v := (y i+y j)/2)
          hy hi hj hne (by linarith) (by linarith) (by linarith) (by linarith) (by ring)).1
    · have he := (replacement (u := l) (v := y i+y j-l) hy hi hj hne le_rfl
        (by linarith) (by linarith) (by linarith) (by ring)).2 (spread_weak hl hix h.le hn)
      nlinarith [mul_pos (sub_pos.mpr hix) (sub_pos.mpr (hix.trans h))]
  exact le_antisymm (le_of_not_gt (aux j i hj hi hjx)) (le_of_not_gt (aux i j hi hj hix))

end PhaseLock
