import Allocation

/-!
# Uniform packing with arbitrarily many deletions

A signed transfer between two fibers of one part detects nonflat
occupancy, including when the sparse-deletion formula does not apply.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {z : V} {p : D → V}

theorem subfamily (hf : Family q F) (hs : G ⊆ F) : Family q G := by
  refine ⟨hf.order,hf.dim,fun x hx y hy => hf.one _ (hs hx) _ (hs hy),fun i v => ?_⟩
  refine le_trans ?_ (hf.bound i v)
  unfold deg
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))

theorem remaining (hp : Plane q F) (hs : H ⊆ F) (hv : v ∈ side F i) :
    deg (F \ H) i v + deg H i v = q := by
  rw [deg_if,deg_if,sum_sdiff hs,← deg_if,regular hp hv]

def sign (v z u : V) : ℝ :=
  (if u=v then 1 else 0) - (if u=z then 1 else 0)

def transfer (q : ℕ) (i : D) (v z : V) (x : D → V) : ℝ :=
  (q+sign v z (x i))/(q:ℝ)^2

omit [Fintype D] in
theorem sign_range (v z u : V) : -1 ≤ sign v z u ∧ sign v z u ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

omit [Fintype D] in
theorem transfer_sum (G : Finset (D → V)) (q : ℕ) (i : D) (v z : V) :
    ∑ x ∈ G, transfer q i v z x =
      ((G.card:ℝ)*q + (deg G i v-deg G i z))/(q:ℝ)^2 := by
  unfold transfer sign
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,deg_if,deg_if]

theorem full_transfer (hp : Plane q F) (hs : H ⊆ F)
    (hv : v ∈ side H i) (hz : z ∈ side H i) {u : V} (hu : u ∈ side F j)
    (he : deg (F \ H) j u = q) :
    ∑ x ∈ slice (F \ H) j u, sign v z (x i) = 0 := by
  have hm : slice (F \ H) j u = slice F j u := by
    refine eq_of_subset_of_card_le (filter_subset_filter _ sdiff_subset) ?_
    have hh := (regular hp hu).trans he.symm
    unfold deg at hh
    exact_mod_cast hh.le
  rw [hm]
  by_cases hn : j=i
  · subst j
    have nh : u ∉ side H i := by
      intro h
      linarith [remaining hp hs hu,deg_pos h]
    have hv' : u ≠ v := by rintro rfl; exact nh hv
    have hz' : u ≠ z := by rintro rfl; exact nh hz
    exact sum_eq_zero fun x hx => by simp [sign,(mem_slice.mp hx).2,hv',hz']
  · rw [slice_total hp hu hn (sign v z)]
    simp [sign,sum_sub_distrib,side_mono hs i hv,side_mono hs i hz]

theorem transfer_feasible (hp : Plane q F) (hs : H ⊆ F)
    (hv : v ∈ side H i) (hz : z ∈ side H i) :
    Packing (F \ H) (transfer q i v z) := by
  have hq := q_two hp.1
  have hh := sq_pos_of_pos (order_pos hp.1)
  refine ⟨fun x _ => div_nonneg (by linarith [(sign_range v z (x i)).1]) hh.le,
    fun j u => ?_⟩
  unfold load transfer
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,div_le_one hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hg := (subfamily hp.1 (sdiff_subset (s := F) (t := H))).bound j u
  change deg (F \ H) j u * (q:ℝ) + _ ≤ _
  rcases hg.eq_or_lt with he|he
  · have hu : u ∈ side F j := by
      by_contra h
      have hg' := outside_zero (show u ∉ side (F \ H) j from fun h' => h (side_mono sdiff_subset _ h'))
      linarith
    rw [full_transfer hp hs hv hz hu he,he,add_zero,sq]
  · have hl := sum_le_sum (s := slice (F \ H) j u) (fun x _ => (sign_range v z (x i)).2)
    rw [sum_const,nsmul_eq_mul,mul_one] at hl
    have hh' : deg (F \ H) j u + 1 ≤ q := by
      unfold deg at he ⊢
      exact_mod_cast Nat.succ_le_iff.mpr (show (slice (F \ H) j u).card < q by exact_mod_cast he)
    unfold deg at *
    nlinarith [mul_le_mul_of_nonneg_right hh' (order_pos hp.1).le]

theorem transfer_gain (hp : Plane q F) (hs : H ⊆ F)
    (hv : v ∈ side H i) (hz : z ∈ side H i) :
    ∑ x ∈ F \ H, transfer q i v z x =
      (F \ H).card/(q:ℝ) + (deg H i z - deg H i v)/(q:ℝ)^2 := by
  have hq := order_pos hp.1
  have he := remaining hp hs (side_mono hs i hv)
  have he' := remaining hp hs (side_mono hs i hz)
  rw [transfer_sum,add_div]
  congr 1
  · rw [div_eq_div_iff (sq_pos_of_pos hq).ne' hq.ne']
    ring
  · congr 1
    linarith

theorem nonflat_gain (hp : Plane q F) (hs : H ⊆ F) (hn : ¬Flat H) :
    ∃ w, Packing (F \ H) w ∧ (F \ H).card/(q:ℝ) + 1/(q:ℝ)^2 ≤ ∑ x ∈ F \ H, w x := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨i,v,hv,z,hz,hne⟩ := hn
  have h {u a : V} (hu : u ∈ side H i) (ha : a ∈ side H i) (hl : deg H i u < deg H i a) :
      ∃ w, Packing (F \ H) w ∧ (F \ H).card/(q:ℝ) + 1/(q:ℝ)^2 ≤ ∑ x ∈ F \ H, w x := by
    refine ⟨_,transfer_feasible hp hs hu ha,?_⟩
    rw [transfer_gain hp hs hu ha]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    rw [le_sub_iff_add_le]
    unfold deg at hl ⊢
    have hh : (slice H i u).card < (slice H i a).card := by exact_mod_cast hl
    exact_mod_cast (show 1+(slice H i u).card ≤ (slice H i a).card by omega)
  exact hne.lt_or_gt.elim (h hv hz) (h hz hv)

theorem uniform_size (hp : Plane q F) (hs : H ⊆ F) :
    (F \ H).card/(q:ℝ) = q-H.card/(q:ℝ) := by
  have hq := order_pos hp.1
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hp.2,Nat.cast_pow,
    sub_div,sq,mul_div_cancel_right₀ _ hq.ne']

theorem uniform_iff (hp : Plane q F) (hs : H ⊆ F) :
    Exact (F \ H) ((F \ H).card/(q:ℝ)) ↔ Flat H := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨w,hw,he⟩ := nonflat_gain hp hs hn
    linarith [h.1 w hw,one_div_pos.mpr (sq_pos_of_pos (order_pos hp.1))]
  · intro h
    refine ⟨fun w hw => ?_,_,constant_matching (subfamily hp.1 sdiff_subset)⟩
    rcases H.eq_empty_or_nonempty with he|hn
    · subst H
      rw [uniform_size hp (empty_subset F),card_empty,Nat.cast_zero,zero_div,sub_zero]
      exact absolute_bound (subfamily hp.1 sdiff_subset) hw
    obtain ⟨p,hk⟩ := peaks_exist hn
    rw [uniform_size hp hs,← (low_weight_iff hp.1 hs hn hk).mpr h]
    exact deletion_bound hp hs hn hk hw

end
end PlanePack
