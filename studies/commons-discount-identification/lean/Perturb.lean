import Threshold

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

theorem small_affine {a b : ℝ} (h : a < b) (w : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, a < b + t*w := by
  have c : Continuous (fun t : ℝ => b + t*w) := by fun_prop
  have e : a < (fun t : ℝ => b + t*w) 0 := by simpa
  exact (c.tendsto _).eventually (eventually_gt_nhds e)

theorem perturb_interior (hA : Interior A) (D : Tech J) :
    ∀ᶠ t : ℝ in 𝓝 0, Interior (A + t • D) := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ j k, 0 < entry (A + t • D) j k := by
    apply eventually_all.mpr
    intro j
    exact eventually_all.mpr fun k => small_affine (hA.1 j k) (entry D j k)
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ∑ k, entry (A + t • D) j k < 1 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [small_affine (hA.2 j) (-∑ k, entry D j k)] with t ht
    change ∑ k, (entry A j k + t * entry D j k) < 1
    rw [sum_add_distrib, ← mul_sum]
    linarith
  exact hp.and hs

variable [Nonempty J]

theorem perturb_formula (hA : Interior A) (hd : Patient d) {a t : ℝ}
    (he : D (probe A c d) = a • A (probe A c d)) (ht : d < 1 + t*a) :
    Resolves (A + t • D) c (d / (1 + t*a)) (probe A c d) := by
  have hact : (A + t • D) (probe A c d) = (1 + t*a) • A (probe A c d) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,he,add_smul,one_smul,mul_smul]
  unfold Resolves
  rw [hact, ← mul_smul, div_mul_cancel₀ _ (hd.1.trans ht).ne']
  exact probe_resolves hA c hd

omit [Fintype J] [Nonempty J] in
theorem perturb_discount (hd : Patient d) {r : ℝ} (hr : d < r) : Patient (d/r) :=
  ⟨div_pos hd.1 (hd.1.trans hr), (div_lt_one (hd.1.trans hr)).mpr hr⟩

theorem gains_exist (hA : Interior A) (hc : Positive c) (hv : Valid S) (hk : K ⊆ S)
    (hp : Parallel A c S D) (hz : Fixed A c K D) :
    ∃ a : ℝ → ℝ, (∀ t ∈ S, D (probe A c t) = a t • A (probe A c t)) ∧
      (∀ t ∈ K, a t = 0) := by
  have h (t : ℝ) : ∃ v : ℝ, t ∈ S → D (probe A c t) = v • A (probe A c t) := by
    by_cases ht : t ∈ S
    · obtain ⟨u,hu⟩ := hp t ht
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun g => (ht g).elim⟩
  choose a ha using h
  refine ⟨a,ha,?_⟩
  intro t ht
  have e := (ha t (hk ht)).symm.trans (hz t ht)
  exact (smul_eq_zero.mp e).resolve_right (probe_ne hA hc (hv _ (hk ht)))

end Commons
