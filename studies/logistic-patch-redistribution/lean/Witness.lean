import Accounting

/-! Every interior ratio of an ordered pair is achieved in isolation. -/
open Finset Filter Topology
noncomputable section
namespace Patch
variable {I : Type*} {H : Habitat I} {i j : I} {z : ℝ}

theorem pair_root (hz : 1 < z) (hk : z * H.k j < H.k i) :
    ∃ t, H.k j < t ∧ z*t < H.k i ∧
      H.a i * z * (H.k i - z*t) = H.a j * (t - H.k j) := by
  have hp := zero_lt_one.trans hz
  have ha := H.pa i
  have hb := H.pa j
  have hd := add_pos (mul_pos ha (pow_pos hp 2)) hb
  refine ⟨(H.a i * z * H.k i + H.a j * H.k j) / (H.a i * z^2 + H.a j),?_,?_,?_⟩
  · rw [lt_div_iff₀ hd]
    linear_combination (H.a i * z) * hk
  · rw [← mul_div_assoc,div_lt_iff₀ hd]
    linear_combination H.a j * hk
  · field_simp
    ring

variable [Fintype I]

theorem pair_witness (hz : 1 < z) (hk : z * H.k j < H.k i) :
    ∃ w x, Reversible w ∧ Steady H w x ∧ x ≠ H.k ∧ x i = z * x j ∧
      ∃ c : ℝ, 0 < c ∧ ∀ p d, score H p d x = c * (p j * z - d i) := by
  classical
  obtain ⟨t,ht,hu,he⟩ := pair_root hz hk
  have tp := (H.pk j).trans ht
  have hmid : t < z*t := lt_mul_of_one_lt_left tp hz
  have hc := ht.trans (hmid.trans hu)
  have hn : j ≠ i := fun h => hc.ne (congrArg H.k h)
  let x := fun l => if l = i then z*t else if l = j then t else H.k l
  have xi : x i = z*t := by simp [x]
  have xj : x j = t := by simp [x,hn]
  have hx : ∀ l, 0 < x l := by
    intro l
    unfold x
    split
    · exact tp.trans hmid
    split
    · exact tp
    · exact H.pk _
  let b := H.a j * t * (t - H.k j)
  have hb : 0 < b := mul_pos (mul_pos (H.pa j) tp) (sub_pos.mpr ht)
  let q := fun l k : I => if l = i then (if k = j then b else 0) else 0
  let a := fun l : I => if l = i then b else 0
  let v := fun k : I => if k = j then b else 0
  have hq : Plan x a v q := by
    constructor
    · intro l k
      unfold q
      split
      · split <;> [exact hb.le; exact le_rfl]
      · exact le_rfl
    · intro l k hk'
      simp [q] at hk'
      by_cases hl : l = i
      · by_cases hk'' : k = j
        · rw [hl,hk'',xi,xj]
          exact hmid
        · simp [hk''] at hk'
      · simp [hl] at hk'
    · intro l
      by_cases hl : l = i <;> simp [a,q,hl]
    · intro k
      simp [v,q]
  obtain ⟨hw,hw'⟩ := realize hq
  have hs : Steady H (conduct x q) x := by
    refine ⟨hx,?_⟩
    intro l
    rw [hw']
    by_cases hl : l = i
    · subst l
      simp [growth,xi,a,v,hn.symm,b]
      linear_combination t * he
    by_cases hl' : l = j
    · subst l
      simp [growth,xj,a,v,hn,b]
      ring
    simp [growth,x,a,v,hl,hl']
  have hm : x ≠ H.k := fun h => hu.ne (xi.symm.trans (congrFun h i))
  refine ⟨_,x,hw,hs,hm,by rw [xi,xj],H.a i * (H.k i - z*t),
    mul_pos (H.pa i) (sub_pos.mpr hu),?_⟩
  intro p d
  unfold score
  have hv (l : I) : H.a l * (p l * max (x l - H.k l) 0 - d l * max (H.k l - x l) 0) =
      (if l = i then -(H.a i * (H.k i - z*t) * d i) else 0) +
      (if l = j then H.a j * (t - H.k j) * p j else 0) := by
    by_cases hl : l = i
    · subst l
      simp only [xi,max_eq_left (sub_nonneg.mpr hu.le),max_eq_right (sub_nonpos.mpr hu.le),
        hn.symm,↓reduceIte]
      ring
    by_cases hl' : l = j
    · subst l
      simp only [xj,max_eq_left (sub_nonneg.mpr ht.le),max_eq_right (sub_nonpos.mpr ht.le),
        hn,↓reduceIte]
      ring
    simp [x,hl,hl']
  simp_rw [hv]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  linear_combination -p j * he

omit [Fintype I] in
theorem failed_pair {p d : I → ℝ} (h : ¬Endpoints H p d) :
    ∃ i j z, 1 < z ∧ z * H.k j < H.k i ∧ p j * z < d i := by
  unfold Endpoints at h
  push Not at h
  obtain ⟨i,j,hk,h⟩ := h
  let u := H.k i / H.k j
  have hu : 1 < u := (one_lt_div (H.pk j)).mpr hk
  have hc : Continuous (fun z : ℝ => p j * z) := continuous_const.mul continuous_id
  by_cases hd : d i ≤ p j
  · have hh : p j * u < d i := by
      unfold u
      rw [← mul_div_assoc,div_lt_iff₀ (H.pk j)]
      exact h hd
    have ht : Tendsto (fun z : ℝ => p j * z) (𝓝[<] u) (𝓝 (p j * u)) :=
      hc.continuousWithinAt
    obtain ⟨z,hz,hz',hz''⟩ := ((ht.eventually_lt_const hh).and
      ((show ∀ᶠ z in 𝓝[<] u, 1 < z from
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_const_lt hu).and
        self_mem_nhdsWithin)).exists
    exact ⟨i,j,z,hz',(lt_div_iff₀ (H.pk j)).mp hz'',hz⟩
  · have hh : p j * 1 < d i := by simpa using lt_of_not_ge hd
    have ht : Tendsto (fun z : ℝ => p j * z) (𝓝[>] 1) (𝓝 (p j * 1)) :=
      hc.continuousWithinAt
    obtain ⟨z,hz,hz',hz''⟩ := ((ht.eventually_lt_const hh).and
      ((show ∀ᶠ z in 𝓝[>] (1:ℝ), z < u from
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const hu).and
        self_mem_nhdsWithin)).exists
    exact ⟨i,j,z,hz'',(lt_div_iff₀ (H.pk j)).mp hz',hz⟩
end Patch
