import Rows

/-!
# The first two gaps in fractional matching

Two local estimates suffice. The second charges a row to a second
unsaturated vertex, which exists if at least two rows are missing.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

theorem some_part (hf : Family q F) : Nonempty D := by
  apply Fintype.card_pos_iff.mp
  rw [hf.dim]
  omega

theorem dimension (hf : Family q F) : (Fintype.card D:ℝ) = q+1 := by
  simp [hf.dim]

theorem q_two (hf : Family q F) : (2:ℝ) ≤ q := by exact_mod_cast hf.order

omit [Fintype D] in
theorem load_nonneg (hw : Packing F w) (i : D) (v : V) : 0 ≤ load F w i v :=
  sum_nonneg fun x hx => hw.1 x (slice_subset hx)

theorem row_equation (hf : Family q F) (hx : x ∈ F) (w : (D → V) → ℝ) :
    score (load F w) x = ∑ y ∈ F, w y + q*w x := by
  rw [scan hf (Subset.refl F) hx,ite_eq_left hx]

theorem count_equation (hf : Family q F) (hx : x ∈ F) :
    score (deg F) x = F.card + (q:ℝ) := by
  rw [count_scan hf (Subset.refl F) hx,ite_eq_left hx]

theorem slack_row (hf : Family q F) (hx : x ∈ F) (w : (D → V) → ℝ) :
    ∑ j, (1-load F w j (x j)) = 1 + (q - ∑ y ∈ F, w y) - q*w x := by
  have he := row_equation hf hx w
  rw [score] at he
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,dimension hf,he]
  ring

theorem slack_count (hf : Family q F) (hx : x ∈ F) :
    ∑ j, ((q:ℝ)-deg F j (x j)) = (q:ℝ)^2-F.card := by
  have he := count_equation hf hx
  rw [score] at he
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,dimension hf,he]
  ring

theorem local_row (hf : Family q F) (hw : Packing F w) (hx : x ∈ F) (i : D) :
    q*w x ≤ q - ∑ y ∈ F, w y + load F w i (x i) := by
  have h := single_le_sum (s := univ) (f := fun j => 1-load F w j (x j))
    (fun j _ => sub_nonneg.mpr (hw.2 j _)) (mem_univ i)
  rw [slack_row hf hx] at h
  linarith

theorem weight_cap (hf : Family q F) (hw : Packing F w) (hx : x ∈ F) :
    q*w x ≤ 1 + (q - ∑ y ∈ F, w y) := by
  obtain ⟨i⟩ := some_part hf
  linarith [local_row hf hw hx i,hw.2 i (x i)]

theorem local_vertex (hf : Family q F) (hw : Packing F w) (i : D) (v : V) :
    (q-deg F i v) * load F w i v ≤ deg F i v * (q-∑ y ∈ F, w y) := by
  have h (x) (hx : x ∈ slice F i v) :
      q*w x ≤ q - ∑ y ∈ F, w y + load F w i v := by
    simpa only [(mem_slice.mp hx).2] using local_row hf hw (slice_subset hx) i
  have he := sum_le_sum h
  rw [← mul_sum,sum_const,nsmul_eq_mul] at he
  unfold deg load at *
  linarith

theorem absolute_bound (hf : Family q F) (hw : Packing F w) :
    ∑ x ∈ F, w x ≤ q := by
  by_contra! h
  obtain ⟨i⟩ := some_part hf
  have hg := (order_pos hf).trans h
  rw [← side_sum F w i] at hg
  have hn : (side F i).Nonempty := by
    by_contra! hne
    simp [hne] at hg
  obtain ⟨v,hv⟩ := hn
  have hu := mul_nonneg (sub_nonneg.mpr (hf.bound i v)) (load_nonneg hw i v)
  have hp : 0 < deg F i v := by linarith [deg_pos hv]
  exact (mul_neg_of_pos_of_neg hp (sub_neg.mpr h)).not_ge
    (hu.trans (local_vertex hf hw i v))

theorem deficit_one (hf : Family q F) (hw : Packing F w)
    (h : (q:ℝ)*(q-∑ y ∈ F, w y) ≤ 1) (i : D) (v : V) :
    q * load F w i v ≤ deg F i v := by
  by_cases ht : deg F i v = q
  · rw [ht]
    exact mul_le_of_le_one_right (order_pos hf).le (hw.2 i v)
  have he : (1:ℝ) ≤ q-deg F i v := by
    have ha := hf.bound i v
    unfold deg at ht ha ⊢
    have hh : (slice F i v).card < q := by exact_mod_cast ha.lt_of_ne ht
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+(slice F i v).card ≤ q by omega)
  have hk := (show load F w i v ≤ _ from le_mul_of_one_le_left (load_nonneg hw i v) he).trans
    (local_vertex hf hw i v)
  linarith [mul_le_mul_of_nonneg_left hk (order_pos hf).le,
    mul_le_mul_of_nonneg_right h (deg_nonneg F i v)]

omit [Fintype D] in
theorem size_weight (i : D)
    (hp : ∀ v ∈ side F i, q*load F w i v ≤ deg F i v) :
    q * (∑ y ∈ F, w y) ≤ F.card := by
  have he := sum_le_sum hp
  rw [← mul_sum,side_sum,deg_sum] at he
  exact he

theorem near_size (hf : Family q F) (hw : Packing F w)
    (h : (q:ℝ)*(q-∑ y ∈ F, w y) ≤ 1) :
    q^2 ≤ F.card + 1 := by
  obtain ⟨i⟩ := some_part hf
  have he := size_weight i fun v _ => deficit_one hf hw h i v
  exact_mod_cast (show (q:ℝ)^2 ≤ F.card+1 by nlinarith)

theorem first_gap (hf : Family q F) (hw : Packing F w)
    (h : (q:ℝ)*(q-∑ y ∈ F, w y) < 1) :
    Plane q F := by
  obtain ⟨i⟩ := some_part hf
  have he := size_weight i fun v _ => deficit_one hf hw h.le i v
  have hh : q^2 < F.card + 1 := by
    exact_mod_cast (show (q:ℝ)^2 < F.card+1 by nlinarith)
  exact ⟨hf,le_antisymm (size_cap hf) (by omega)⟩

theorem first_rigidity (hf : Family q F) (hw : Packing F w)
    (h : (q:ℝ)*(q-∑ y ∈ F, w y) ≤ 1) (hn : F.card < q^2) :
    F.card+1 = q^2 ∧ (q:ℝ)*(q-∑ y ∈ F, w y) = 1 ∧ ∀ x ∈ F, q*w x = 1 := by
  have he : (q:ℝ)*(q-∑ y ∈ F, w y) = 1 :=
    h.eq_or_lt.resolve_right fun hl => hn.ne (first_gap hf hw hl).2
  have hc : F.card+1 = q^2 := le_antisymm hn (near_size hf hw h)
  have hc' : (F.card:ℝ)+1 = (q:ℝ)^2 := by exact_mod_cast hc
  have hh (i : D) (v : V) (hv : v ∈ side F i) :
      q * load F w i v = deg F i v := by
    refine (sum_eq_sum_iff_of_le (s := side F i)
      (fun v _ => deficit_one hf hw h i v)).mp ?_ v hv
    rw [← mul_sum,side_sum,deg_sum]
    nlinarith
  refine ⟨hc,he, fun x hx => ?_⟩
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => hh i (x i) (in_side hx i))
  rw [← mul_sum] at hs
  change q * score (load F w) x = score (deg F) x at hs
  rw [row_equation hf hx,count_equation hf hx] at hs
  apply mul_left_cancel₀ (order_pos hf).ne'
  nlinarith

theorem constant_matching (hf : Family q F) :
    Packing F (fun _ => 1/(q:ℝ)) ∧ ∑ _x ∈ F, 1/(q:ℝ) = F.card/(q:ℝ) := by
  have hp := order_pos hf
  refine ⟨⟨fun _ _ => div_nonneg zero_le_one hp.le, fun i v => ?_⟩,?_⟩
  · rw [load_const,← mul_div_assoc,mul_one]
    exact (div_le_one hp).mpr (hf.bound _ _)
  · rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

end
end PlanePack
