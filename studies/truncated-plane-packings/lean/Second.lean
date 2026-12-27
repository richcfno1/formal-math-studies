import Gap

/-! A second lost row forces a strictly bigger fractional deficit
as soon as the order exceeds two. -/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

theorem second_defect (hf : Family q F) (hs : F.card+2 ≤ q^2)
    (hx : x ∈ F) (hi : deg F i (x i) + 1 = q) :
    ∃ j, i ≠ j ∧ deg F j (x j) < q := by
  by_contra! hn
  have he (j) (_ : j ∈ univ) (hj : j ≠ i) : (q:ℝ) - deg F j (x j) = 0 :=
    sub_eq_zero.mpr (le_antisymm (hn j hj.symm) (hf.bound j _))
  have h := slack_count hf hx
  rw [sum_eq_single_of_mem i (mem_univ i) he] at h
  have h' : (F.card:ℝ)+2 ≤ (q:ℝ)^2 := by exact_mod_cast hs
  linarith

theorem pair_charge (hf : Family q F) (hw : Packing F w) (hx : x ∈ F)
    (hn : i ≠ j) :
    q*w x ≤ q - ∑ y ∈ F, w y - 1 + load F w i (x i) + load F w j (x j) := by
  classical
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun j => 1-load F w j (x j))
    (subset_univ {i,j}) (fun j _ _ => sub_nonneg.mpr (hw.2 _ _))
  rw [sum_pair hn,slack_row hf hx] at hs
  linarith

theorem max_excess (hf : Family q F)
    (he : (F.card:ℝ) < q * (∑ y ∈ F, w y)) :
    ∃ i v, v ∈ side F i ∧ deg F i v < q * load F w i v ∧
      ∀ j z, z ∈ side F j → q*load F w j z - deg F j z ≤ q*load F w i v - deg F i v := by
  classical
  obtain ⟨k⟩ := some_part hf
  have hn : ¬∀ v ∈ side F k, (q:ℝ) * load F w k v ≤ deg F k v :=
    fun h => he.not_ge (size_weight k h)
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := hn
  let S := univ.biUnion fun j => (side F j).image fun u => (j,u)
  have hs (i) (v) : (i,v) ∈ S ↔ v ∈ side F i := by simp [S]
  obtain ⟨⟨i,v⟩,h,hmax⟩ := exists_max_image S
    (fun p => q*load F w p.1 p.2 - deg F p.1 p.2)
    ⟨(k,z),(hs k z).mpr hz⟩
  exact ⟨i,v,(hs i v).mp h,sub_pos.mp ((sub_pos.mpr hz').trans_le
    (hmax (k,z) ((hs _ _).mpr hz))),fun j u hu => hmax (j,u) ((hs _ _).mpr hu)⟩

/-- Any local excess over the uniform packing can occur only in
a class of size q−1, below the second threshold. -/
theorem excess_size (hf : Family q F) (hw : Packing F w)
    (h : ((q:ℝ)-1)*(q-∑ y ∈ F, w y) < 1)
    (hp : deg F i v < q * load F w i v) :
    deg F i v + 1 = q := by
  have hq := q_two hf
  have h₁ : deg F i v < q :=
    hp.trans_le (mul_le_of_le_one_right (order_pos hf).le (hw.2 i v))
  have h₂ : (q:ℝ)*(q-∑ y ∈ F, w y) < 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (absolute_bound hf hw))]
  have hg : (q:ℝ) < deg F i v + 2 := by
    by_contra! hh
    have hx := local_vertex hf hw i v
    have hz := mul_le_mul_of_nonneg_right hh (load_nonneg hw i v)
    have hb : 2*load F w i v ≤ deg F i v * (q-∑ y ∈ F, w y) := by linarith
    linarith [mul_le_mul_of_nonneg_left hb (order_pos hf).le,
      mul_le_mul_of_nonneg_right h₂.le (deg_nonneg F i v)]
  unfold deg at hg h₁ ⊢
  have ha : (slice F i v).card < q := by exact_mod_cast h₁
  have hb : q < (slice F i v).card + 2 := by exact_mod_cast hg
  exact_mod_cast (show (slice F i v).card + 1 = q by omega)

theorem second_gap (hf : Family q F) (hw : Packing F w) (hs : F.card+2 ≤ q^2) :
    1 ≤ ((q:ℝ)-1)*(q-∑ y ∈ F, w y) := by
  by_contra! h
  have hq := q_two hf
  have hp := order_pos hf
  have he : (F.card:ℝ) < q * (∑ y ∈ F, w y) := by
    have hc : (F.card:ℝ)+2 ≤ (q:ℝ)^2 := by exact_mod_cast hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (absolute_bound hf hw))]
  obtain ⟨i,v,_,hz,hm⟩ := max_excess hf he
  have hi := excess_size hf hw h hz
  have hrow (x) (hx : x ∈ slice F i v) :
      q*w x ≤ q - ∑ y ∈ F, w y - 1 + 2 * load F w i v := by
    obtain ⟨hx,heq⟩ := mem_slice.mp hx
    obtain ⟨j,hij,hj⟩ := second_defect hf hs hx (i := i) (by rw [heq]; exact hi)
    have hle : deg F j (x j) + 1 ≤ q := by
      unfold deg at hj ⊢
      have : (slice F j (x j)).card < q := by exact_mod_cast hj
      exact_mod_cast Nat.succ_le_iff.mpr this
    have he' : load F w j (x j) ≤ load F w i v := by
      apply le_of_mul_le_mul_left _ hp
      linarith [hm j (x j) (in_side hx _)]
    have h' := pair_charge hf hw hx hij
    rw [heq] at h'
    linarith
  have hb := sum_le_sum hrow
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hb
  have hc : ((slice F i v).card:ℝ) = (q:ℝ)-1 := by unfold deg at hi; linarith
  rw [hc] at hb
  have hf' := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (hw.2 i v))
  unfold load at *
  linarith only [h,hb,hf']

theorem full_value (hp : Plane q F) : Exact F q := by
  obtain ⟨hw,he⟩ := constant_matching hp.1
  refine ⟨fun _ h => absolute_bound hp.1 h,_,hw,?_⟩
  rw [he,hp.2,Nat.cast_pow,sq,mul_div_cancel_right₀ _ (order_pos hp.1).ne']

theorem runner_up (hf : Family q F) (hc : F.card+1 = q^2) :
    Exact F (q - 1/(q:ℝ)) := by
  have hq := order_pos hf
  obtain ⟨hw,he⟩ := constant_matching hf
  refine ⟨fun w h => ?_,_,hw,?_⟩
  · by_contra! hgt
    have he' : q - ∑ y ∈ F, w y < 1/(q:ℝ) := by linarith
    rw [lt_div_iff₀ hq,mul_comm] at he'
    have := (first_gap hf h he').2
    omega
  · rw [he,div_eq_iff hq.ne',sub_mul,div_mul_cancel₀ _ hq.ne']
    have hh : (F.card:ℝ)+1 = (q:ℝ)^2 := by exact_mod_cast hc
    linarith

end
end PlanePack
