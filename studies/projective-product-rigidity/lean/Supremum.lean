import Optimization
import Mathlib.Topology.Algebra.Ring.Real

/-! # Strictly positive gates give the same supremum -/
namespace Projective
open Finset Filter Topology
variable {I K : Type}

/-- Every inserted diagonal is invertible and strictly positive on its diagonal. -/
def full : {I : Type} → Cascade K I → Matrix I K ℝ → Prop
  | _, .last A, M => M = A.data
  | _, @Cascade.next _ _ _ _ _ A C, M => ∃ d B, (∀ i, 0 < d i) ∧ full C B ∧ M = mix A.data B d

theorem full_gated {C : Cascade K I} {M : Matrix I K ℝ} (h : full C M) : gated C M := by
  induction C with
  | last A => exact h
  | @next I J _ ne A C ih =>
    rw [full] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    obtain ⟨j⟩ := ne
    exact ⟨d,B,⟨fun i => (hd i).le,j,hd j⟩,ih hB,rfl⟩

theorem perturb {C : Cascade K I} {M : Matrix I K ℝ} (h : gated C M) :
    ∃ P : ℝ → Matrix I K ℝ, P 0 = M ∧ (∀ t, 0 < t → full C (P t)) ∧
      ∀ i j, ContinuousAt (fun t => P t i j) 0 := by
  induction C with
  | last A => exact ⟨fun _ => M,rfl,fun _ _ => h,fun _ _ => continuousAt_const⟩
  | next A C ih =>
    rw [gated] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    obtain ⟨P,h₀,hp,hc⟩ := ih hB
    refine ⟨fun t => mix A.data (P t) (fun i => d i+t),?_,?_,?_⟩
    · simp [h₀]
    · intro t ht
      exact ⟨_,_,fun i => add_pos_of_nonneg_of_pos (hd.1 i) ht,hp t ht,rfl⟩
    · intro i j
      simp only [mix_entry]
      unfold ContinuousAt
      exact tendsto_finsetSum _ fun k _ =>
        (continuousAt_const.add continuousAt_id).mul (continuousAt_const.mul (hc k j))

variable [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

theorem positive_approximation {C : Cascade K I} {M : Matrix I K ℝ} (h : gated C M)
    {a : ℝ} (ha : 0 ≤ a) (ht : a < tau M) :
    ∃ N, full C N ∧ a < tau N := by
  obtain ⟨P,h₀,hp,hc⟩ := perturb h
  have hM := gated_positive h
  obtain ⟨hcap,i,j,k,l,he⟩ := tau_exact hM
  have hneg : gap (P 0) a i j k l < 0 := by
    rw [h₀,← he]
    exact gap_lt hM ha hcap.2.2.1 ht i j k l
  have hf : ContinuousAt (fun t => gap (P t) a i j k l) 0 :=
    (continuousAt_const.mul ((hc i l).mul (hc j k))).sub
      (continuousAt_const.mul ((hc i k).mul (hc j l)))
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), gap (P t) a i j k l < 0 :=
    hf.continuousWithinAt.eventually (gt_mem_nhds hneg)
  obtain ⟨t,ht',htp⟩ := (hlt.and self_mem_nhdsWithin).exists
  have hN := gated_positive (full_gated (hp t htp))
  have hN' := (tau_exact hN).1
  refine ⟨P t,hp t htp,?_⟩
  by_contra! hle
  have hn := hN'.2.2.2 i j k l
  rcases hle.eq_or_lt with eq|lt
  · exact ht'.not_ge (eq ▸ hn)
  · exact ht'.not_ge (hn.trans (gap_lt hN hN'.2.1 (ht.trans hcap.2.2.1) lt i j k l).le)

theorem positive_supremum (C : Cascade K I) :
    IsLUB {a | ∃ M, full C M ∧ tau M = a} (pathValue C) := by
  obtain ⟨_,M,hm,he⟩ := path_optimum C
  have h := thin_gated hm
  constructor
  · rintro _ ⟨N,hN,rfl⟩
    exact path_bound (full_gated hN)
  · intro a ha
    obtain ⟨P,_,hp,_⟩ := perturb h
    have h₁ := hp 1 one_pos
    have hn : 0 ≤ a := (tau_exact (gated_positive (full_gated h₁))).1.2.1.trans
      (ha (show tau (P 1) ∈ {u | ∃ M, full C M ∧ tau M = u} from ⟨P 1,h₁,rfl⟩))
    by_contra! hlt
    obtain ⟨N,hN,hgt⟩ := positive_approximation h hn (hlt.trans_eq he.symm)
    exact hgt.not_ge (ha ⟨N,hN,rfl⟩)

end Projective
