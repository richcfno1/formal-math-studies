import Design

/-! Every worst realization is a vertex of the jitter box. -/

noncomputable section
namespace Stencil
open Finset

theorem interior_split {q t : ℝ} (hq : RangeOK q) (ht : q < t) (hu : t < 1) :
    ∃ a b, q ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ gm a b = t := by
  let r := min (t/q) (1/t)
  have hp := hq.1.trans ht
  have hr : 1 < r :=
    lt_min ((one_lt_div hq.1).mpr ht) ((one_lt_div hp).mpr hu)
  have h := zero_lt_one.trans hr
  refine ⟨t/r,t*r,?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ h,mul_comm]
    exact (le_div_iff₀ hq.1).mp (min_le_left _ _)
  · rw [div_lt_iff₀ h]; nlinarith
  · nlinarith
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  rw [gm,show t/r*(t*r) = t*t by field_simp,Real.sqrt_mul_self hp.le]

variable {I : Type*} [Fintype I] [LinearOrder I] [Nontrivial I]
variable {x m : Nodes I} {q L : ℝ} {h : I} {k : ℕ}

theorem extremal_endpoint (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) (hm : m ∈ Jitter q)
    (he : ∀ z ∈ Jitter q, cost k (realize x z) ≤ cost k (realize x m)) (i : I) :
    m i = q ∨ m i = 1 := by
  by_contra! hn
  obtain ⟨a,b,ha,hat,hbt,hb,hab⟩ := interior_split hq
    (lt_of_le_of_ne (hm.1 i) hn.1.symm) (lt_of_le_of_ne (hm.2 i) hn.2)
  let tweak (t : ℝ) := Function.update m i t
  have hfit {t : ℝ} (ht : q ≤ t) (ht' : t ≤ 1) : tweak t ∈ Jitter q := by
    constructor
    · intro j
      change q ≤ Function.update m i t j
      by_cases hj : j = i
      · rwa [hj,Function.update_self]
      rw [Function.update_of_ne hj]
      exact hm.1 j
    intro j
    change Function.update m i t j ≤ 1
    by_cases hj : j = i
    · rwa [hj,Function.update_self]
    rw [Function.update_of_ne hj]
    exact hm.2 j
  have ha' := hfit ha (hat.le.trans (hm.2 i))
  have hb' := hfit ((hm.1 i).trans hbt.le) hb
  have ha'' := physical hq hL hx ha'
  have hb'' := physical hq hL hx hb'
  have hg : middle (realize x (tweak a)) (realize x (tweak b)) = realize x m := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [realize,middle,tweak,Function.update_self]
      rw [mul_comm a,mul_comm b,gm_scale (hL.le.trans (hx.2.1 _).1),hab,mul_comm]
    have hh : 0 ≤ m j*x j := mul_nonneg (hq.1.le.trans (hm.1 _)) (hL.le.trans (hx.2.1 _).1)
    simp only [middle,realize,tweak,Function.update_of_ne hj,gm_self hh]
  obtain ⟨j,hj⟩ := exists_ne i
  have hd : realize x (tweak a) i * realize x (tweak b) j ≠
      realize x (tweak a) j * realize x (tweak b) i := by
    simp only [realize,tweak,Function.update_self,Function.update_of_ne hj]
    have hgt := mul_pos (hq.1.trans_le (hm.1 j)) (hL.trans_le (hx.2.1 j).1)
    rw [mul_comm (m j*x j)]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (hat.trans hbt)
      (hL.trans_le (hx.2.1 _).1)) hgt).ne
  have hs := cost_strict ha'' hb'' hj.symm hk hd
  rw [hg] at hs
  linarith only [hs,he _ ha',he _ hb']

theorem all_realizations (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) (hm : m ∈ Jitter q) :
    cost k (realize x m) ≤ worst k q x := by
  have hc : ContinuousOn (fun m => cost k (realize x m)) (Jitter q) :=
    continuous_cost (f := realize x) k
      (fun i => ((continuous_apply i).mul continuous_const).continuousOn)
      (fun _ hh => physical hq hL hx hh)
  obtain ⟨z,hz,he⟩ := (show IsCompact (Jitter q : Set (Nodes I)) from isCompact_Icc).exists_isMaxOn
    ⟨m,hm⟩ hc
  have hh := extremal_endpoint hq hL hx hk hz (fun _ ha => he ha)
  let e (i : I) := decide (z i = q)
  have hu : z = corner q e := by
    funext i
    rcases hh i with hi|hi
    · simp [e,corner,hi]
    rw [corner,hi]
    split
    next hh =>
      have hu : z i = q := of_decide_eq_true hh
      exact hi.symm.trans hu
    rfl
  apply le_trans (he hm)
  rw [hu]
  exact corner_cost _ _ _ _

theorem robust_radius (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) (R : ℝ) :
    (∃ A : Nodes I → Nodes I → ℝ,
      ∀ m ∈ Jitter q, Bounds k (realize x m) (A m) R) ↔ worst k q x ≤ R := by
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨e,he⟩ := choose_corner k q x
    rw [he]
    exact unbeatability (physical hq hL hx (corner_mem hq e)) hk (hA _ (corner_mem hq e))
  intro hr
  refine ⟨fun m => estimate k (realize x m),?_⟩
  intro m hm P hp y hy
  exact (achieve (physical hq hL hx hm) hk _ hp y hy).trans
    ((all_realizations hq hL hx hk hm).trans hr)

end Stencil
