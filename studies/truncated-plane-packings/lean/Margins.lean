import Second

/-!
# Deficit moments and the size of a side

A family with t absent rows has exactly q active vertices per part if
t² < q. This is derived from the incidence pattern. It is not an input
alphabet restriction.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {t : ℕ}

theorem short_order (hs : t^2 < q) : (t:ℝ) < q := by
  exact_mod_cast (show t < q by nlinarith)

theorem short_degree (hf : Family q F) (hc : F.card+t=q^2)
    (hv : v ∈ side F i) : (q:ℝ)-t ≤ deg F i v := by
  obtain ⟨x,hx,rfl⟩ := side_witness hv
  have he : (F.card:ℝ)+t = (q:ℝ)^2 := by exact_mod_cast hc
  have h := single_le_sum (s := univ) (f := fun j => (q:ℝ)-deg F j (x j))
    (fun j _ => sub_nonneg.mpr (hf.bound j _)) (mem_univ i)
  rw [slack_count hf hx] at h
  linarith

omit [Fintype D] in
theorem margin (F : Finset (D → V)) (i : D) (q : ℕ) :
    ∑ v ∈ side F i, ((q:ℝ)-deg F i v) =
      q*(side F i).card-(F.card:ℝ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,deg_sum,mul_comm]

theorem at_least_q (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q) (i : D) :
    q ≤ (side F i).card := by
  have hm := sum_nonneg (s := side F i) (f := fun v => (q:ℝ)-deg F i v)
    (fun v _ => sub_nonneg.mpr (hf.bound i v))
  rw [margin] at hm
  by_contra! h
  have he : (F.card:ℝ)+t = (q:ℝ)^2 := by exact_mod_cast hc
  have hh : ((side F i).card:ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_iff.mpr h
  nlinarith [short_order hs, mul_le_mul_of_nonneg_left hh (order_pos hf).le]

theorem defect_moment (hf : Family q F) (hc : F.card+t = q^2) :
    ∑ i, ∑ v ∈ side F i, deg F i v * ((q:ℝ)-deg F i v) = (F.card:ℝ) * t := by
  have h := pair_sum F (fun i v => (q:ℝ)-deg F i v)
  have he : (F.card:ℝ)+t = (q:ℝ)^2 := by exact_mod_cast hc
  rw [h]
  have ht (x) (hx : x ∈ F) : score (fun i v => (q:ℝ)-deg F i v) x = t := by
    rw [score,slack_count hf hx]
    linarith
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]

theorem side_size (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q) (i : D) :
    (side F i).card = q := by
  classical
  have hq := order_pos hf
  have ht := short_order hs
  have he : (F.card:ℝ)+t = (q:ℝ)^2 := by exact_mod_cast hc
  refine le_antisymm ?_ (at_least_q hf hc hs i)
  by_contra! hbig
  have h₀ (j : D) :
      (t:ℝ)+(if i=j then (q:ℝ) else 0) ≤ ∑ v ∈ side F j, ((q:ℝ)-deg F j v) := by
    rw [margin]
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl]
      have h : (q:ℝ)+1 ≤ (side F i).card := by exact_mod_cast Nat.succ_le_iff.mpr hbig
      nlinarith [mul_le_mul_of_nonneg_left h hq.le]
    · rw [ite_eq_right hij]
      have h : (q:ℝ) ≤ (side F j).card := by exact_mod_cast at_least_q hf hc hs j
      nlinarith [mul_le_mul_of_nonneg_left h hq.le]
  have h₁ (j : D) :
      ((q:ℝ)-t)*(t+(if i=j then (q:ℝ) else 0)) ≤
        ∑ v ∈ side F j, deg F j v * ((q:ℝ)-deg F j v) := by
    refine le_trans (mul_le_mul_of_nonneg_left (h₀ j) (sub_nonneg.mpr ht.le)) ?_
    rw [mul_sum]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
      (short_degree hf hc hv) (sub_nonneg.mpr (hf.bound _ _))
  have h₂ := sum_le_sum (s := univ) (fun j _ => h₁ j)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,dimension hf,
    sum_ite_eq,ite_eq_left (mem_univ _),defect_moment hf hc] at h₂
  have ht' : (t:ℝ)^2 < q := by exact_mod_cast hs
  linarith only [h₂,congrArg (· * (t:ℝ)) he, mul_lt_mul_of_pos_left ht' hq]

theorem plane_side (hp : Plane q F) (i : D) : (side F i).card = q :=
  side_size hp.1 (t := 0) (by simpa using hp.2) (by have := hp.1.order; simp;omega) i

theorem regular (hp : Plane q F) (hv : v ∈ side F i) : deg F i v = q := by
  have h := short_degree hp.1 (t := 0) (by simpa using hp.2) hv
  simp only [Nat.cast_zero,sub_zero] at h
  exact le_antisymm (hp.1.bound i v) h

theorem thin (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q) (ht : 0<t) :
    ∃ i v, v ∈ side F i ∧ (slice F i v).card+1=q := by
  by_contra! hn
  have hq := short_order hs
  have he : (F.card:ℝ)+t = (q:ℝ)^2 := by exact_mod_cast hc
  have h₁ (i : D) (v) (hv : v ∈ side F i) :
      deg F i v * ((q:ℝ)-deg F i v) ≤ ((q:ℝ)-2) * (q-deg F i v) := by
    have h := hf.bound i v
    rcases h.eq_or_lt with h' | h'
    · simp [h']
    have hh : deg F i v + 2 ≤ q := by
      unfold deg at h' ⊢
      have : (slice F i v).card < q := by exact_mod_cast h'
      have := hn i v hv
      exact_mod_cast (show (slice F i v).card + 2 ≤ q by omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)
  have h₂ (i : D) :
      ∑ v ∈ side F i, deg F i v * ((q:ℝ)-deg F i v) ≤ ((q:ℝ)-2)*t := by
    refine (sum_le_sum (h₁ i)).trans_eq ?_
    rw [← mul_sum,margin,side_size hf hc hs]
    congr 1
    nlinarith
  have h₃ := sum_le_sum (s := univ) fun i _ => h₂ i
  rw [defect_moment hf hc,sum_const,nsmul_eq_mul,card_univ,dimension hf] at h₃
  rw [← mul_assoc] at h₃
  have hp : (0:ℝ)<t := by exact_mod_cast ht
  nlinarith [le_of_mul_le_mul_right h₃ hp]

/-- Surjectivity of each two-part projection of a completed plane. -/
theorem slice_image (hl : Linear F) (hne : i ≠ j) (v : V) :
    (side (slice F i v) j).card = (slice F i v).card := by
  refine card_image_of_injOn ?_
  intro x hx y hy he
  exact collision hl (slice_subset hx) (slice_subset hy) hne
    ((mem_slice.mp hx).2.trans (mem_slice.mp hy).2.symm) he

omit [Fintype D] in
theorem side_mono (hs : G ⊆ F) (i : D) : side G i ⊆ side F i :=
  image_subset_image hs

theorem projected (hp : Plane q F) (hne : i ≠ j) (hv : v ∈ side F i) :
    side (slice F i v) j = side F j := by
  refine eq_of_subset_of_card_le (side_mono slice_subset j) ?_
  rw [plane_side hp,slice_image hp.1.one hne]
  have h := regular hp hv
  unfold deg at h
  exact_mod_cast h.ge

theorem exists_other (hf : Family q F) (i : D) : ∃ j, i ≠ j := by
  classical
  have h : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),
      card_univ,hf.dim,Nat.add_sub_cancel]
    have := hf.order
    omega
  obtain ⟨j,hj⟩ := h
  exact ⟨j,(mem_erase.mp hj).1.symm⟩

theorem slice_total (hp : Plane q F) (hv : v ∈ side F i) (hne : i ≠ j)
    (f : V → ℝ) :
    ∑ x ∈ slice F i v, f (x j) = ∑ z ∈ side F j, f z := by
  rw [← projected hp hne hv, side, sum_image]
  exact card_image_iff.mp (slice_image hp.1.one hne v)

end
end PlanePack
