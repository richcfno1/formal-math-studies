import Interpolation

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

def adjust (A : Tech J) (U : S → Tech J) (r : S → ℝ) : Tech J :=
  A + ∑ d : S, (d.val / r d - 1) • U d

omit [Fintype J] [Nonempty J] in
theorem adjust_probe {U : S → Tech J}
    (hu : ∀ t d : S, U t (probe A c d) = if t = d then A (probe A c d) else 0)
    (r : S → ℝ) (d : S) :
    adjust A U r (probe A c d) = (d.val / r d) • A (probe A c d) := by
  unfold adjust
  rw [LinearMap.add_apply,LinearMap.sum_apply]
  simp [hu,smul_ite,sub_smul,add_sub_cancel]

omit [Fintype J] [Nonempty J] in
theorem adjust_at (A : Tech J) (U : S → Tech J) (hv : Valid S) :
    adjust A U (fun d => d.val) = A := by
  have h (d : S) : d.val / d.val - 1 = 0 := by rw [div_self (hv d d.property).1.ne',sub_self]
  simp [adjust,h]

omit [Nonempty J] in
theorem perturb_many (hA : Interior A) (U : S → Tech J) (hv : Valid S) :
    ∀ᶠ r : S → ℝ in 𝓝 (fun d : S => d.val), Interior (adjust A U r) := by
  let e := fun d : S => d.val
  have hc (j k : J) : ContinuousAt (fun r => entry (adjust A U r) j k) e := by
    simp only [entry,adjust,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    have hn (i : S) : e i ≠ 0 := (hv _ i.property).1.ne'
    refine ContinuousAt.add continuousAt_const ?_
    apply tendsto_finsetSum
    intro i _
    change ContinuousAt (fun r : S → ℝ => (i.val / r i - 1) * U i (Pi.single k 1) j) e
    exact ((continuousAt_const.div (continuous_apply i).continuousAt (hn i)).sub
      continuousAt_const).mul continuousAt_const
  have hp : ∀ᶠ r in 𝓝 e, ∀ j k, 0 < entry (adjust A U r) j k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    exact (hc j k).eventually (eventually_gt_nhds (by
      change 0 < entry (adjust A U e) j k
      rw [show adjust A U e = A from adjust_at A U hv]
      exact hA.1 j k))
  have hs : ∀ᶠ r in 𝓝 e, ∀ j, ∑ k, entry (adjust A U r) j k < 1 := by
    refine eventually_all.mpr fun j => ?_
    have g : ContinuousAt (fun r => ∑ k, entry (adjust A U r) j k) e :=
      tendsto_finsetSum _ (fun k _ => hc j k)
    exact g.eventually (eventually_lt_nhds (by
      change ∑ k, entry (adjust A U e) j k < 1
      rw [show adjust A U e = A from adjust_at A U hv]
      exact hA.2 j))
  exact hp.and hs

def reassign (δ : I → ℝ) (r : support δ → ℝ) (i : I) : ℝ :=
  r ⟨δ i,support_mem δ i⟩

theorem local_freedom (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hx : Nash A g c δ X) (hy : Cyclic A c)
    (hs : (support δ).card ≤ Fintype.card J) :
    ∀ᶠ r : support δ → ℝ in 𝓝 (fun d : support δ => d.val),
      ∃ B, Interior B ∧ Discounts (reassign δ r) ∧ Nash B g c (reassign δ r) X := by
  obtain ⟨U,hu⟩ := response_selectors hA hc hy (support_valid hδ) hs
  have hr : ∀ᶠ r : support δ → ℝ in 𝓝 (fun d : support δ => d.val),
      Discounts (reassign δ r) := by
    apply eventually_all.mpr
    intro i
    have h := (continuous_apply (⟨δ i,support_mem δ i⟩ : support δ) (A := fun _ => ℝ)).tendsto
      (fun d => d.val)
    exact (h.eventually (eventually_gt_nhds (hδ i).1)).and
      (h.eventually (eventually_lt_nhds (hδ i).2))
  filter_upwards [hr,perturb_many hA U (support_valid hδ)] with r he hb
  refine ⟨_,hb,he,(nash_observed hb hc he).mpr ⟨hx.1,?_⟩⟩
  intro i
  rw [observe_probe hA hc hδ hx]
  have eq : adjust A U r (probe A c (δ i)) =
      (δ i / reassign δ r i) • A (probe A c (δ i)) :=
    adjust_probe hu r ⟨δ i,support_mem δ i⟩
  unfold Resolves
  rw [eq, ← mul_smul,mul_div_cancel₀ _ (he i).1.ne']
  exact probe_resolves hA c (hδ i)

end Commons
