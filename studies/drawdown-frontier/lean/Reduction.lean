import Lift

/-! Reweight successors by their fraction of the total surplus. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

variable {I : Type} [Fintype I] {w y : I → ℝ} {K : I → Law}

theorem surplus_sum (sw : ∑ i, w i = 1) (ew : ∑ i, w i * y i = x) (c : ℝ) :
    ∑ i, w i * (y i - c) = x - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sw, ew, one_mul]

theorem floor_fork (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (ew : ∑ i, w i * y i = h m) (lo : ∀ i, h m ≤ y i)
    (a : ∀ i, K i ∈ convexHull ℝ (family h B t (max m (y i)) (y i)))
    (hm : h m ≤ m) : fork m w y K = freeze (t+1) m := by
  have eq := surplus_sum sw ew (h m)
  rw [sub_self] at eq
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (lo i)))).mp eq
  funext F
  unfold fork
  calc
    _ = ∑ i, w i * freeze (t+1) m F := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rcases mul_eq_zero.mp (hz i hi) with h0|hm'
      · rw [h0, zero_mul, zero_mul]
      have e := sub_eq_zero.mp hm'
      have z := a i
      rw [e, max_eq_left hm] at z
      simp [e, max_eq_left hm, floor_hull z, push, freeze, List.replicate_succ]
    _ = _ := by rw [← Finset.sum_mul, sw, one_mul]

theorem combine (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (ew : ∑ i, w i * y i = x) (lo : ∀ i, h m ≤ y i) (hx : h m < x)
    (a : ∀ i, ∃ A ∈ convexHull ℝ (family h B (t+1) m x),
      Balance h m x (y i) t (K i) A) :
    fork m w y K ∈ convexHull ℝ (family h B (t+1) m x) := by
  choose A ha ea using a
  let v := fun i => w i * (y i - h m) / (x - h m)
  have d := sub_pos.mpr hx
  have sv : ∑ i, v i = 1 := by
    unfold v
    simp only [div_eq_mul_inv, ← Finset.sum_mul, surplus_sum sw ew, mul_inv_cancel₀ d.ne']
  have nv (i) : 0 ≤ v i :=
    div_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (lo i))) d.le
  have e : fork m w y K = ∑ i, v i • A i := by
    funext F
    simp only [fork, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sub_left_injective (b := freeze (t+1) m F)
    dsimp only
    rw [← surplus_sum sw (y := fun i => push (max m (y i)) (K i) F) rfl,
        ← surplus_sum sv (y := fun i => A i F) rfl]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold v
    field_simp
    linear_combination w i * ea i F
  rw [e]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => nv i) sv (fun i _ => ha i)

theorem reduce_tree (f : Floor h B) (a : Attain h B t m x L) :
    L ∈ convexHull ℝ (family h B t m x) := by
  induction t generalizing L m x with
  | zero =>
    rw [Attain] at a
    exact subset_convexHull ℝ _ ⟨[], rfl, trivial, a.2⟩
  | succ t ih =>
    rw [Attain] at a
    obtain ⟨s, I, iI, w, y, K, hw, sw, ew, hK, rfl⟩ := a
    have low (i) : h m ≤ y i := by
      rcases le_total (y i) m with hy|hy
      · have e := (current (hK i)).2.2.1
        rwa [max_eq_left hy] at e
      · exact (f m s.1 s.2.1).le.trans hy
    have c (i) := ih (hK i)
    rcases s.2.2.1.eq_or_lt with e|hx
    · rw [← e] at ew ⊢
      rw [floor_fork hw sw ew low c (f m s.1 s.2.1).le]
      refine subset_convexHull ℝ _ ⟨m :: List.replicate t m, by simp, ?_, ?_⟩
      · refine ⟨le_rfl, s.2.1, ?_⟩
        suffices ∀ n, Plan B m (List.replicate n m) from this t
        intro n
        induction n with
        | zero => trivial
        | succ n i => rw [List.replicate_succ]; exact ⟨le_rfl, s.2.1, i⟩
      · funext F
        simp [ladder, win]
    · exact combine hw sw ew low hx (fun i => lift_child f s (current (hK i)).2.1 (c i))

theorem hull_iff (f : Floor h B) (s : State h B m x) :
    Attain h B t m x L ↔ L ∈ convexHull ℝ (family h B t m x) :=
  ⟨reduce_tree f, implement f s⟩

end RecordLaw
