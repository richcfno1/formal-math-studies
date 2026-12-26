import Completion

/-!
At most two frame vertices can be neighbors. The mass of vertices with
fewer than two neighbors measures the defect in the five degree sums.
-/

namespace OddCut

open Finset
open scoped Classical

variable {V : Type} {R : V → V → Prop} {c : I → V} {x y : V} {i j : I}

def Label (R : V → V → Prop) (c : I → V) (x : V) (i : I) : Prop :=
  ∀ k, Near i k → R x (c k)

def Sparse (R : V → V → Prop) (c : I → V) (x : V) : Prop := ¬∃ i, Label R c x i

theorem label_neighbors (h : Label R c x i) (hf : Free R) (hc : Frame R c)
    (k : I) (he : R x (c k)) : Near i k := by
  by_contra hn
  obtain ⟨t, ht, ht'⟩ := far_common _ _ hn
  exact hf.2 _ _ _ he (hc _ _ ht') (h _ ht)

theorem frame_antichord (hf : Free R) (hc : Frame R c) :
    R (c i) (c j) ↔ Near i j :=
  ⟨label_neighbors (hc i) hf hc j, hc i j⟩

theorem label_far (hf : Free R) (hx : Label R c x i) (hy : Label R c y j)
    (he : R x y) : Near i j := by
  by_contra hn
  obtain ⟨k,hik,hjk⟩ := far_common _ _ hn
  exact hf.2 _ _ _ he (hy _ hjk) (hx _ hik)

theorem sparse_unique (hf : Free R) (hc : Frame R c) (h : Sparse R c x)
    (hi : R x (c i)) (hj : R x (c j)) : i = j := by
  by_contra hn
  have hfar : ¬Near i j := fun e => hf.2 _ _ _ hi (hc _ _ e) hj
  obtain ⟨k,hik,hjk⟩ := far_common _ _ hfar
  apply h
  refine ⟨k, fun l hkl => ?_⟩
  have choices : ∀ a b m t : I, a ≠ b → Near a m → Near b m → Near m t →
      t = a ∨ t = b := by decide
  rcases choices i j k l hn hik hjk hkl with rfl | rfl <;> assumption

theorem frame_count (hf : Free R) (hc : Frame R c) (x : V) :
    (∑ k, bit (R x (c k))) + bit (Sparse R c x) ≤ 2 := by
  by_cases hs : Sparse R c x
  · rw [bit_true hs]
    by_cases he : ∃ i, R x (c i)
    · obtain ⟨i,hi⟩ := he
      rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ h =>
        bit_false fun hk => h (sparse_unique hf hc hs hk hi)), bit_true hi]
      norm_num
    · push Not at he
      simp [bit_false (he _)]
  · rw [bit_false hs, add_zero]
    obtain ⟨i,hi⟩ := not_not.mp hs
    calc
      _ ≤ ∑ k : I, (bit (k = nx i) + bit (k = pv i)) := by
        refine sum_le_sum fun k _ => ?_
        by_cases h : R x (c k)
        · rw [bit_true h]
          rcases label_neighbors hi hf hc k h with h' | h'
          · rw [bit_true h']; exact le_add_of_nonneg_right (bit_nonneg _)
          · rw [bit_true h']; exact le_add_of_nonneg_left (bit_nonneg _)
        · rw [bit_false h]
          exact add_nonneg (bit_nonneg _) (bit_nonneg _)
      _ = 2 := by simp [sum_add_distrib, bit_dec]; norm_num

variable [Fintype V] {w : V → ℝ} {d : ℝ}

def MinDeg (w : V → ℝ) (R : V → V → Prop) (d : ℝ) : Prop :=
  ∀ x, d ≤ mass w (R x)

theorem sparse_mass (hw : Prob w) (hf : Free R) (hc : Frame R c)
    (hd : MinDeg w R d) : mass w (Sparse R c) ≤ 2 - 5 * d := by
  have h := avg_le hw (frame_count hf hc)
  rw [avg_add, avg_sum] at h
  have hdeg (i : I) : d ≤ avg w (fun x => bit (R x (c i))) := by
    have he : (fun x => R x (c i)) = R (c i) :=
      funext fun x => propext ⟨hf.1 _ _, hf.1 _ _⟩
    change d ≤ mass w (fun x => R x (c i))
    rw [he]
    exact hd _
  have ht := sum_le_sum (s := univ) fun i _ => hdeg i
  rw [five_sum, five_sum] at ht
  rw [five_sum] at h
  unfold mass
  linarith

/-- Common neighbors of a nonedge avoid the neighborhood of a witness. -/
theorem common_mass (hw : Prob w) (hf : Free R) (hs : Saturated R)
    (hd : MinDeg w R d) (hne : x ≠ y) (hxy : ¬ R x y) :
    3 * d - 1 ≤ mass w (fun z => R x z ∧ R y z) := by
  obtain ⟨u,hu,hv⟩ := hs _ _ hne hxy
  have hh (z : V) :
      bit (R x z) + bit (R y z) + bit (R u z) - bit (R x z ∧ R y z) ≤ 1 := by
    by_cases hz : R u z
    · simp [bit, hz, show ¬ R x z from hf.2 _ _ _ hu hz,
          show ¬ R y z from hf.2 _ _ _ hv hz]
    · by_cases hx : R x z <;> by_cases hy : R y z <;> norm_num [bit, hz, hx, hy]
  have h := avg_le hw hh
  simp only [avg_sub, avg_add] at h
  have h1 := hd x
  have h2 := hd y
  have h3 := hd u
  unfold mass at *
  linarith

end OddCut
