import Budget

/-!
# A sharp allocation of deficits

Commit all parts with collisions to a largest fiber. Use parts with
singleton fibers to equalize the scores on deleted rows. Off those rows,
the uniqueness of pair intersections caps the score automatically.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {p : D → V} {a : D → V → ℝ}

def free (H : Finset (D → V)) (p : D → V) (i : D) : ℝ :=
  if top H p i = 1 then 1 else 0

def count (H : Finset (D → V)) (p : D → V) : ℝ := ∑ i, free H p i

def pick (H : Finset (D → V)) (p : D → V) (i : D) (v : V) : ℝ :=
  if top H p i = 1 then 0 else if p i = v then 1 else 0

def remainder (H : Finset (D → V)) (p : D → V) (x : D → V) : ℝ :=
  (1+shortfall H p - shortfall H p * score (pick H p) x)/count H p

def bank (H : Finset (D → V)) (p : D → V) (i : D) (v : V) : ℝ :=
  shortfall H p * pick H p i v + free H p i * load H (remainder H p) i v

omit [Fintype D] in
theorem pick_free_mass (hs : H ⊆ F) (hk : Peaks H p) (i : D) :
    ∑ v ∈ side F i, pick H p i v = 1-free H p i := by
  have hp := side_mono hs i (hk i).1
  by_cases he : top H p i = 1 <;> simp [pick,free,he,hp]

omit [Fintype D] in
theorem picked_mass (hk : Peaks H p) (i : D) :
    ∑ v ∈ side H i, deg H i v * pick H p i v = top H p i-free H p i := by
  by_cases he : top H p i = 1
  · simp [he,pick,free]
  · unfold top at he
    simp [pick,he,free,mul_ite,(hk i).1,top]

theorem pick_sum (hk : Peaks H p) :
    ∑ x ∈ H, score (pick H p) x = total H p-count H p := by
  rw [← pair_sum,total,count,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => picked_mass hk i

omit [Fintype D] in
theorem pick_cost (i : D) (hv : v ∈ side H i) :
    pick H p i v ≤ deg H i v - 1 := by
  have hn := deg_pos hv
  by_cases he : top H p i = 1
  · simp [pick,he,sub_nonneg.mpr hn]
  by_cases hv' : p i = v
  · subst v
    have h : 2 ≤ deg H i (p i) := by
      have hh := hn.lt_of_ne (Ne.symm he)
      unfold deg at hh ⊢
      exact_mod_cast Nat.succ_le_iff.mpr (show 1 < (slice H i (p i)).card by exact_mod_cast hh)
    rw [pick,ite_eq_right he,ite_eq_left rfl]
    linarith
  · simp [pick,he,hv',sub_nonneg.mpr hn]

theorem pick_bound (hf : Family q F) (hs : H ⊆ F) (hx : x ∈ H) :
    score (pick H p) x ≤ H.card-1 := by
  have hb := sum_le_sum (s := univ) (fun i _ => pick_cost (p := p) i (in_side hx i))
  have he := count_scan hf hs (hs hx)
  rw [score,ite_eq_left hx] at he
  rw [sum_sub_distrib,he,sum_const,nsmul_eq_mul,card_univ,dimension hf] at hb
  unfold score
  linarith

theorem free_pos (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) : 0 < count H p := by
  have ht : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hn
  have hh := sum_le_sum (fun _ hx => pick_bound (p := p) hf hs hx)
  rw [pick_sum hk,sum_const,nsmul_eq_mul] at hh
  unfold Abundant at ha
  nlinarith

theorem rest_pos (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) (hx : x ∈ H) : 0 < remainder H p x := by
  have hp := (ratio hf hs hn hk).1
  refine div_pos ?_ (free_pos hf hs hn hk ha)
  linarith [reserve hf hs hn hk ha,mul_le_mul_of_nonneg_left (pick_bound (p := p) hf hs hx) hp.le]

theorem rest_sum (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) : ∑ x ∈ H, remainder H p x = shortfall H p := by
  unfold remainder
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,div_eq_iff (free_pos hf hs hn hk ha).ne',
    sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,pick_sum hk]
  linarith [(ratio hf hs hn hk).2]

omit [Fintype D] in
theorem load_extension (hs : H ⊆ F) (w : (D → V) → ℝ) (i : D) :
    ∑ v ∈ side F i, load H w i v = ∑ x ∈ H, w x := by
  rw [← side_sum H w i]
  refine (sum_subset (side_mono hs i) ?_).symm
  intro v _ hv
  rw [load_if]
  exact sum_eq_zero fun x hx => ite_eq_right (show x i ≠ v from fun he => hv (he ▸ in_side hx i))

theorem bank_margin (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) : Margin F (bank H p) (shortfall H p) := by
  constructor
  · intro i v _
    have hu : 0 ≤ pick H p i v := by unfold pick;split_ifs <;> norm_num
    have hv : 0 ≤ free H p i := by unfold free;split <;> norm_num
    exact add_nonneg (mul_nonneg (ratio hf hs hn hk).1.le hu)
      (mul_nonneg hv (sum_nonneg fun _ hx => (rest_pos hf hs hn hk ha (slice_subset hx)).le))
  · intro i
    unfold bank
    rw [sum_add_distrib,← mul_sum,← mul_sum,pick_free_mass hs hk,
      load_extension hs,rest_sum hf hs hn hk ha]
    ring

omit [Fintype D] in
theorem solo_fiber (hk : Peaks H p) (hx : x ∈ H) (hi : top H p i = 1) :
    slice H i (x i) = {x} := by
  have hle := (hk i).2 (x i)
  change deg H i (x i) ≤ top H p i at hle
  rw [hi,deg] at hle
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_slice.mpr ⟨hx,rfl⟩))
  rw [card_singleton]
  exact_mod_cast hle

theorem bank_hole (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) (hx : x ∈ H) : score (bank H p) x = 1+shortfall H p := by
  have he (i : D) : free H p i * load H (remainder H p) i (x i) =
      free H p i * remainder H p x := by
    by_cases hi : top H p i = 1
    · rw [load,solo_fiber hk hx hi,sum_singleton]
    · simp [free,hi]
  unfold score bank
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  change shortfall H p * score (pick H p) x + count H p * remainder H p x = _
  rw [remainder,mul_div_cancel₀ _ (free_pos hf hs hn hk ha).ne']
  ring

theorem bank_peak : Concentrated F H p (bank H p) := by
  intro i v _ hv
  by_cases he : top H p i = 1
  · have hn : v ∉ side H i := by
      intro hh
      linarith [deg_pos hh]
    have hz : slice H i v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hn ((mem_slice.mp hx).2 ▸ in_side (mem_slice.mp hx).1 i)
    simp [bank,pick,he,load,hz]
  · have hn : p i ≠ v := by rintro rfl;exact lt_irrefl _ hv
    simp [bank,pick,free,he,hn]

theorem score_cap (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) (hm : Margin F a (shortfall H p)) (hc : Concentrated F H p a)
    (hx : x ∈ F) (hx' : x ∉ H) : score a x ≤ 1+shortfall H p := by
  have h (i : D) : a i (x i) ≤ deg H i (x i)*shortfall H p := by
    rcases ((hk i).2 (x i)).eq_or_lt with he|he
    · rw [he]
      exact (margin_cap hm i _ (in_side hx i)).trans
        (le_mul_of_one_le_left (ratio hf hs hn hk).1.le (top_pos hk i))
    · rw [hc i _ (in_side hx i) he]
      exact mul_nonneg (deg_nonneg _ _ _) (ratio hf hs hn hk).1.le
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  have he := count_scan hf hs hx
  rw [score,ite_eq_right hx',add_zero] at he
  rw [← sum_mul,he] at ht
  exact ht.trans (reserve hf hs hn hk ha)

theorem deletion_exact (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (ha : Abundant H p) : Exact (F \ H) (value q H p) := by
  have hm := bank_margin hp.1 hs hn hk ha
  have he : Hollow F H (recover q (bank H p) (shortfall H p)) := by
    constructor
    · apply recovered_packing hp hm
      intro x hx
      by_cases hh : x ∈ H
      · exact (bank_hole hp.1 hs hn hk ha hh).le
      · exact score_cap hp.1 hs hn hk ha hm bank_peak hx hh
    · intro x hx
      rw [recover,bank_hole hp.1 hs hn hk ha hx,sub_self,zero_div]
  obtain ⟨hw,hu⟩ := restrict_hollow he
  exact ⟨fun _ h => deletion_bound hp hs hn hk h,_,hw,hu.trans (recovered_total hp hm)⟩

end
end PlanePack
