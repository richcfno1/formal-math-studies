import Ordinal

/-! Sharp threshold coupling by two translated intersections of quantile intervals.
This includes ties, atoms and zero total mass. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


section Maximum
variable {ι : Type} [Fintype ι] [Nonempty ι]

def peak (g : ι → ℝ) : ℝ := univ.sup' univ_nonempty g

theorem le_peak (g : ι → ℝ) (i : ι) : g i ≤ peak g := le_sup' g (mem_univ i)

theorem peak_le {g : ι → ℝ} {a : ℝ} (h : ∀ i, g i ≤ a) : peak g ≤ a :=
  sup'_le _ _ fun i _ => h i

theorem peak_eq (g : ι → ℝ) : ∃ i, peak g = g i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty g
  exact ⟨i,h⟩

end Maximum

def block (l u a b : ℝ) : ℝ := (min u b - min l b) - (min u a - min l a)

theorem block_symm (l u a b : ℝ) : block l u a b = block a b l u := by
  rw [block, block, min_comm u b, min_comm l b, min_comm u a, min_comm l a]
  ring

theorem block_zero {l u a b : ℝ} (h : l ≤ u) (g : a ≤ b) (c : b ≤ l) :
    block l u a b = 0 := by
  rw [block, min_eq_right (c.trans h), min_eq_right c, min_eq_right (g.trans (c.trans h)),
    min_eq_right (g.trans c)]
  ring

theorem block_nn {l u a b : ℝ} (h : l ≤ u) (g : a ≤ b) : 0 ≤ block l u a b := by
  rcases le_total b l with c | c
  · exact le_of_eq (block_zero h g c).symm
  rw [block, min_eq_left c]
  rcases le_total l a with e | e
  · rw [min_eq_left e]
    exact sub_nonneg.mpr (sub_le_sub (min_le_min_left u g) le_rfl)
  · rw [min_eq_right (e.trans h), min_eq_right e, sub_self, sub_zero]
    exact sub_nonneg.mpr (le_min h c)

def portion (p q : Marg n) (z : ℝ) : Tab n := fun i j =>
  block (pre p i) (pre p (i.val+1)) (pre q j + z) (pre q (j.val+1) + z)

def rotate (p q : Marg n) (z : ℝ) : Tab n := portion p q (-z) + portion p q (total p - z)

variable {p q : Marg n} {z : ℝ}

theorem portion_nn (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (a : ℝ) :
    Nonneg (portion p q a) := fun _ _ =>
  block_nn (pre_mono hp (Nat.le_succ _)) (add_le_add (pre_mono hq (Nat.le_succ _)) le_rfl)

theorem portion_row (p q : Marg n) (a : ℝ) (i : Level n) :
    row (portion p q a) i = block (pre p i) (pre p (i.val+1)) a (total q + a) := by
  let f (k : ℕ) := min (pre p (i.val+1)) (pre q k+a) - min (pre p i) (pre q k+a)
  change (∑ j : Level n, (f (j.val+1) - f j)) = _
  rw [sum_step]
  simp only [f, pre_full, pre_zero, zero_add, block]

theorem portion_col (p q : Marg n) (a : ℝ) (j : Level n) :
    col (portion p q a) j = block (pre q j+a) (pre q (j.val+1)+a) 0 (total p) := by
  unfold col portion
  simp_rw [block_symm (a := pre q j + a)]
  let f (k : ℕ) := min (pre q (j.val+1)+a) (pre p k) - min (pre q j+a) (pre p k)
  change (∑ i : Level n, (f (i.val+1) - f i)) = _
  rw [sum_step]
  simp only [f, pre_full, pre_zero, block]

theorem rotate_row (hp : ∀ i, 0 ≤ p i) (he : total p = total q) (hz : z ≤ total p)
    (h0 : 0 ≤ z) : row (rotate p q z) = p := by
  funext i
  simp only [rotate, row, total, Pi.add_apply, sum_add_distrib]
  change row (portion p q (-z)) i + row (portion p q (total p-z)) i = _
  rw [portion_row, portion_row, ← he, block, block, ← sub_eq_add_neg,
    min_eq_right (show -z ≤ pre p i from (neg_nonpos.mpr h0).trans (pre_nn hp _)),
    min_eq_right (show -z ≤ pre p (i.val+1) from (neg_nonpos.mpr h0).trans (pre_nn hp _)),
    min_eq_left ((pre_le hp (i.val+1)).trans (le_add_of_nonneg_right (sub_nonneg.mpr hz))),
    min_eq_left ((pre_le hp i).trans (le_add_of_nonneg_right (sub_nonneg.mpr hz)))]
  linarith [pre_step p i]

theorem block_slide (l u a b c : ℝ) :
    block (l+c) (u+c) a b = block l u (a-c) (b-c) := by
  have h (x y : ℝ) : min (x+c) y = min x (y-c) + c := by
    rw [min_add, sub_add_cancel]
  simp only [block, h]
  ring

theorem rotate_col (hq : ∀ i, 0 ≤ q i) (he : total p = total q) (hz : z ≤ total p)
    (h0 : 0 ≤ z) : col (rotate p q z) = q := by
  funext j
  simp only [rotate, col, Pi.add_apply, sum_add_distrib]
  change col (portion p q (-z)) j + col (portion p q (total p-z)) j = _
  rw [portion_col, portion_col, block_slide, block_slide,
    show 0 - -z = z by ring, show total p - (total p-z) = z by ring,
    block, block, sub_neg_eq_add, he,
    min_eq_left ((pre_le hq (j.val+1)).trans (le_add_of_nonneg_right h0)),
    min_eq_left ((pre_le hq j).trans (le_add_of_nonneg_right h0))]
  have hc : 0 - (total q-z) ≤ 0 := by rw [← he]; linarith
  rw [min_eq_right (hc.trans (pre_nn hq _)), min_eq_right (hc.trans (pre_nn hq _))]
  linarith [pre_step q j]

theorem portion_total (p q : Marg n) (a : ℝ) :
    total (row (portion p q a)) = block a (total q + a) 0 (total p) := by
  rw [total]
  simp_rw [portion_row, block_symm (a := a)]
  let f (k : ℕ) := min (total q+a) (pre p k) - min a (pre p k)
  change (∑ i : Level n, (f (i.val+1) - f i)) = _
  rw [sum_step]
  simp only [f, pre_full, pre_zero, block]

theorem rotate_cost (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (he : total p = total q) (hz : z ≤ total p) (h0 : 0 ≤ z) {d : Rule n}
    (hc : ∀ i : Level n, pre q (d i) - pre p i ≤ z) :
    loss d (rotate p q z) ≤ z := by
  have ht : total (row (portion p q (total p-z))) = z := by
    rw [portion_total, block, ← he]
    have ht := sub_nonneg.mpr hz
    have hu := le_add_of_nonneg_right (a := total p) ht
    rw [min_eq_right hu, min_eq_left (sub_le_self _ h0), min_eq_right (h0.trans (hz.trans hu)),
      min_eq_right ht]
    ring
  refine le_trans ?_ ((loss_le (portion_nn hp hq (total p-z)) d).trans_eq ht)
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  split
  next hj =>
    have h : pre q (j.val+1) + -z ≤ pre p i := by
      linarith [hc i, pre_mono hq (show j.val + 1 ≤ d i from hj)]
    simp only [rotate, Pi.add_apply]
    rw [show portion p q (-z) i j = 0 from block_zero (pre_mono hp (Nat.le_succ _))
      (add_le_add (pre_mono hq (Nat.le_succ _)) le_rfl) h, zero_add]
  · rfl

/-- A complete threshold test for feasibility below a prescribed loss. -/
theorem transport_iff (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : total p = total q)
    {d : Rule n} (hd : ValidRule d) (a : ℝ) :
    (∃ w, Nonneg w ∧ row w = p ∧ col w = q ∧ loss d w ≤ a) ↔
    ∀ i : Level n, pre q (d i) - pre p i ≤ a := by
  constructor
  · rintro ⟨w,hw,rfl,rfl,h⟩ i
    exact (cut_le hw i hd).trans h
  intro h
  let g (i : Level n) := pre q (d i) - pre p i
  have h0 : 0 ≤ peak g := by
    apply le_trans _ (le_peak g 0)
    simpa only [g, Fin.val_zero, pre_zero, sub_zero] using
      pre_nn hq (d 0)
  have hz : peak g ≤ total p := by
    rw [he]
    exact peak_le fun i => (sub_le_self _ (pre_nn hp _)).trans (pre_le hq _)
  exact ⟨rotate p q (peak g), fun i j => add_nonneg (portion_nn hp hq _ i j)
    (portion_nn hp hq _ i j), rotate_row hp he hz h0, rotate_col hq he hz h0,
    (rotate_cost hp hq he hz h0 (d := d) (le_peak g)).trans (peak_le h)⟩

end IV
