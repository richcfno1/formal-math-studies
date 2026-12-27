import Sharp

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def errors (m v : ℕ → ℝ) (n : ℕ) (i : ℕ) := |solve m n i - solve v n i|

def deviations (m v : ℕ → ℝ) (i : ℕ) := |v i - m i|

def PowerLaw (d : ℕ) (F : (ℕ → ℝ) → ℝ) :=
  ∀ (t : ℝ), 0 < t → ∀ x, F (fun i => t * x i) = t^d * F x

def Output (n d : ℕ) (F : (ℕ → ℝ) → ℝ) :=
  PowerLaw d F ∧
  (∀ x y : ℕ → ℝ, (∀ i < n, 0 ≤ x i ∧ x i ≤ y i) → F x ≤ F y) ∧
  (∀ (f : ℝ → ℕ → ℝ) (x : ℕ → ℝ),
    (∀ i < n, Tendsto (fun t => f t i) (𝓝[>] (0 : ℝ)) (𝓝 (x i))) →
    Tendsto (fun t => F (f t)) (𝓝[>] (0 : ℝ)) (𝓝 (F x)))

def Controls (n : ℕ) (R : ℕ → ℝ) (F G : (ℕ → ℝ) → ℝ) (C : ℝ) :=
  ∀ m v, Admissible R m n → Admissible R v n → F (errors m v n) ≤ C * G (deviations m v)

theorem error_limit (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) (hi : i < n) :
    Tendsto (fun t => t⁻¹ * errors m (move m w t) n i) (𝓝[>] (0:ℝ)) (𝓝 (cost R w i)) := by
  have h := (joint_limit hr ha hw hi).abs
  rw [abs_of_nonneg (cost_nonneg (prefix_caps hr (show i+1 ≤ n from hi)) hw)] at h
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine h.congr' (ht.mono (fun t hp => ?_))
  simp only [abs_mul,abs_inv,abs_of_pos hp,errors,div_eq_inv_mul]

theorem transfer {F G : (ℕ → ℝ) → ℝ} {C : ℝ} {d : ℕ} (hr : Caps R n)
    (hf : Output n d F) (hg : PowerLaw d G) :
    Controls n R F G C ↔ ∀ w, Weights w → F (cost R w) ≤ C * G w := by
  constructor
  · intro h u hu
    obtain ⟨m,hm⟩ := realize R n
    have hb := admitted hr hm (cap_box hr)
    have hl := hf.2.2 (fun t i => t⁻¹ * errors m (move m u t) n i)
      (cost R u) (fun _ hi => error_limit hr hm hu hi)
    apply le_of_tendsto hl
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    refine (ht.and (near_admissible hr hm hu)).mono (fun t ⟨hp,hv⟩ => ?_)
    have he : deviations m (move m u t) = fun i => t * u i := by
      funext i
      rw [deviations,move,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hp.le (hu.2 i))]
    have hx := h m _ hb hv
    rw [he,hg t hp,← mul_left_comm] at hx
    rw [hf.1 t⁻¹ (inv_pos.mpr hp),inv_pow,inv_mul_le_iff₀ (pow_pos hp d)]
    exact hx
  · intro h m v hm hv
    have hw : Weights (deviations m v) :=
      ⟨by rw [deviations,hm.1,hv.1,sub_self,abs_zero],fun _ => abs_nonneg _⟩
    apply le_trans _ (h _ hw)
    apply hf.2.1
    intro i hi
    have hh : Noise (deviations m v) m v n 1 := fun j _ => by rw [one_mul]; exact le_rfl
    exact ⟨abs_nonneg _,by simpa only [errors,one_mul] using simultaneous_bound hr hm hv hh i hi⟩

end Echo
